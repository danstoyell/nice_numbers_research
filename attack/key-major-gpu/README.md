# Key-major join on the GPU

A port of the [key-major join](../key-major-join/REPORT.md) to the GPU, in CubeCL 0.10, the same framework and version
as the public client. It runs on Metal, Vulkan, DX12, CUDA and HIP, and its kernels use only 32-bit integers, since
Apple GPUs emulate 64-bit ones.

**Status (December 2, 2026).**
- **Exact on a software GPU.** Everything below ran on Mesa's software Vulkan driver here
  ([logs](results/software-vulkan-20261202)).
  - Brute force agrees on 7 ranges at bases 28–45: tops, pairs, AND survivors and the candidate sets themselves.
  - A CPU join agrees on two base-62 keys, count for count. For example, one key has 88,749 tops, 907,103 bottoms,
    2,639,456,028 pairs, 5,473,250 AND survivors and 4,016 candidates.
  - The exact check accepts 69 in base 10 and agrees with the host on 100,000 base-62 numbers.
- **Measured on an Apple M4 (Metal), December 2** ([results](results/Dans-MacBook-Air-20261202-1807)).
  - Every exactness check above also passes on Metal.
  - Base 62 runs at 6.31×10¹⁴ numbers per second, 16.5 ms per key, unchanged over 10 minutes.
  - That is about 2.7× the client's whole-base rate on the same Mac (2.4–3.2× with field-to-field spread), below the
    3–15× estimate. The client's own RESULT line from the handoff over-counts; the results README explains the
    baseline.
- **The estimate it has to beat.** The [GPU ceiling](../gpu-ceiling/REPORT.md) estimates 3–15× over the client's GPU
  path, and at most about 55× for any overlap join.

## Round 2 (December 3): squeezing the join

The M4 run (6.3×10¹⁴ numbers per second, 2.7× the client) spent 14.6 of 16.5 ms per key in the join. That is about
10 GPU operations per pair test, where the instruction count says about 1.2. Changes, all exact on the software
driver ([logs](results/software-vulkan-20261203)):

- **Bank conflicts.** Digit plane d of word w was at d·32 + w, so every lane of a SIMD group reading the same word
  of different digits hit one bank. The planes are now padded to 33 words. Tops stay in global memory, and shared
  memory holds 12.5 KB per workgroup instead of 20 KB.
- **Accumulators in registers.** The join's eight word accumulators were an array indexed at run time; they are
  now plain variables.
- **Cross digits.** A bottom's cross data is loaded once, on its first passing pair. The check stops at the first
  failing digit.
- **Tops on two-digit limbs.** With f0 even, as at base 62, P², P³ and the block's other end are computed in radix
  b²: a quarter of the multiplications. On the software driver, tops are 1.5× faster.
- **Two four-Russians join variants** (`KMG_JOIN=4r5` / `4r6`). They read 13 or 11 table rows per word instead of
  the 2k = 18 digit planes, 256 tops per pass.
- **The exact check reads the candidate count on the device**, which removes one wait per batch of keys.

`./bench_matrix.sh` times every variant on a real GPU ([HANDOFF.md](HANDOFF.md), round 2).

## Why it should be faster than the client's GPU join

Per number at base 62, counted with the client's own code on a production field (see the GPU ceiling, §1):

| | Client GPU path, shape (10, 6, 2) | This port, shape (9, 9, 4) |
|---|---|---|
| Pair tests | 2.3×10⁻⁴ | 2.6×10⁻⁴ |
| Pairs passing the AND | 9.8×10⁻⁶ | 5.3×10⁻⁷ |
| Full checks | 6.4×10⁻⁷ | 4×10⁻¹⁰ |
| Bottom entries built | 6.2×10⁻⁷ | 8.7×10⁻⁸ |
| Top candidates certified | 1.2×10⁻⁶ | 5×10⁻⁸ |

- **The pair tests are equal.** Both designs do about the same number per number, at about the same cost each.
- **Everything else is 7–1,600× smaller here.** The gain depends on how much of the client's GPU time goes to that
  other work.

## The pipeline

Work goes one **group** of keys at a time: the 62 keys that share all key digits but the highest. For each group:

1. **`parent_kernel`, once per group.** It extends every bottom prefix by the group's low key digits, computing
   columns f0 to k−2 of R² and R³ and keeping the residues whose digits are still distinct.
2. **For each batch of keys**, which defaults to 8 and is capped by the device's largest buffer:
   - `top_kernel` certifies every prefix-list entry P = Q·b^o + K. It compares the leading digits of (PW)² and
     (PW)³ with those of the block's other end, PW + W − 1, from the top down to position k + j. Only P², P³ and
     shifts are needed.
   - `leaf_kernel` adds the key's highest digit: the last bottom column and the cross data
     (digits k…k+j of R² and R³).
   - `join_kernel` uses one workgroup per (bottom class, key).
     - It moves 1,024 compatible tops at a time into shared memory as 64 digit-planes.
     - Each bottom ORs the planes of its 2k digits over 8 words at once. A zero bit is a pair whose digit sets are
       disjoint.
     - Each such pair then has its j cross digits computed: (⌊R²/b^k⌋ + 2R·Q) and (⌊R³/b^k⌋ + 3R²·Q) mod b^j.
       Pairs whose cross digits are distinct from each other and from both sets become candidates.
   - `check_kernel` rebuilds n² and n³ of each candidate and tests niceness exactly.

## On the software driver (not a GPU timing)

On 4 vCPUs emulating a GPU, the port runs base-62 keys at 2.3×10¹³ numbers per second, 450 ms per key.
- The join takes 96% of that: 432 ms. Tops take 8.9 ms, leaves 8.8 ms, parents 0.8 ms per key, and the exact
  check 0.5 ms.
- The per-key counts match the CPU program's: 89,350 tops, 909,000 bottoms, 2.66×10⁹ pairs, 5.5×10⁶ AND
  survivors and 4,132 candidates.
- These timings say nothing about a real GPU. They do say the join is the stage to watch.

## Commands

```sh
cargo build --release
./target/release/key_major_gpu nicetest
./verify.sh                                                     # brute force, bases 28-45
./target/release/key_major_gpu verify-keys 62 9 9 4 <klow> <dt>...   # base-62 keys vs a CPU join
./target/release/key_major_gpu bench 62 9 9 4 <groups> <keys/group> <seed> [kb pfrac bfrac]
./target/release/key_major_gpu client 62 <field size> <fields> <seed>  # the client's own GPU path
```

## Limits

- **Edge blocks are skipped.** As in the CPU version, only whole top blocks are searched. Up to one block of W = b^f0
  numbers at each end of a base's range is left for the plain check.
- **Shape limits.** f0 ≤ 4, the key b^o below 2³¹ and k ≤ 10. At base 62 this allows (9, 9, 4) but not (10, 9) or
  (9, 10).
- **The work unit differs.** A group is a digit slice of the whole base: every n with given digits at positions
  4–7, and any digit at position 8. At base 62 it holds 62 keys of about 10¹³ numbers each. The server hands out
  contiguous fields, so using this in the public search needs a new kind of work unit. The client's own field-shaped
  join cannot use the long bottoms this relies on, because it would have to rebuild them for every field.
