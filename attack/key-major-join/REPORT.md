# Key-major join: a CPU search 15–24× faster than the client's CPU path, short of the 100× goal

## Verdict

- **The goal was at least 100× per thread. I did not reach it.** The new search
  ([`keymajor.c`](keymajor.c)) is 15–24× faster per thread than the public client's CPU path on the same numbers:

  | Base | Client, 1 thread | This search, 1 thread | Speedup |
  |---|---|---|---|
  | 62 | 4.78×10¹² | 1.15×10¹⁴ | **24×** |
  | 60 | 2.60×10¹² | 5.78×10¹³ | **22×** |
  | 58 | 1.08×10¹² | 1.68×10¹³ | **15.5×** |

  - Rates are numbers per second, sampled at random across the base's whole range.
  - Both programs ran alone on the same 2.1 GHz Xeon, one thread each.
  - Each client figure is from the faster of two builds (§2).
  - The speedups carry about ±10%.
- **It is exact.**
  - Its survivors match brute force exactly on six ranges at bases 28–38, and so do its counts of pairs that pass the
    cross-digit check.
  - Every fast path matches exact reference code, on millions of cases.
  - The final niceness check recognizes 69 in base 10.
  - The 1,268 keys timed for the benchmarks contained no nice number.
- **100× is out of reach for this design.** At base 62 the 100× budget is 22 ms per key. Testing the key's 2.7×10⁹
  (top, bottom) pairs alone takes 37 ms, with a bit-sliced test that costs 0.03 cycles per pair.
  - A longer certificate halves the pairs per number. But it shrinks the other side's list per key to a few
    percent of a 512-lane block, and the measured shape ran 9× slower.
  - A shorter one doubles the pairs, and ran at half the speed (§4).
- **It does not speed up the public search as it runs today (§7).**
  - The public search is all GPUs. In November every sampled nice-only submission came from a GPU, and CPU-only
    detailed mode covered about a millionth as much range.
  - One of those GPUs, an RX 9070 XT, does about 2.2×10¹⁵ numbers per second, as much as 19 threads of this search.
  - **Corrected December 2:** this bullet first said a GPU port would gain 1–2×. Counting the client's GPU work on
    a production field showed that estimate was too low. Its shape, fixed by contiguous fields, does as many pair
    tests per number as this search, but 18× more survivors and 1,600× more full checks. A port plausibly gains
    3–15×, which is still an estimate. No overlap join can exceed about 55× the client on that GPU
    ([GPU ceiling](../gpu-ceiling/REPORT.md)).
- **Scale of the win, if it did carry over.** By this repository's rule of thumb, cost grows about 0.4 orders of
  magnitude per base ([PROGRESS.md](../../PROGRESS.md#search-improvements)). By that rule:
  - 15–24× would be worth about three bases;
  - a 3–15× GPU port would be worth one to three.

  Neither turns the search into a proof. Only a second nice number or a proof that 69 is alone counts.

## 1. What the client does, and what changes

The client ([wasabipesto/nice](https://github.com/wasabipesto/nice) at
[4c4432f](https://github.com/wasabipesto/nice/tree/4c4432f), v3.4.9-dev) already runs an overlap join on the CPU
([`cpu_join.rs`](https://github.com/wasabipesto/nice/blob/4c4432f/common/src/cpu_join.rs)). For each field (in these
benchmarks, 10¹⁵–10¹⁷ consecutive numbers):

1. It lists, per key, the "tops": high parts of n whose square and cube have repeat-free leading digits.
2. It lists the "bottoms": residues whose square and cube have repeat-free trailing digits.
3. It tests each top against the bottoms of the digit-sum classes it can pair with, one 64-bit AND of their digit
   masks per pair.

The search here keeps that split and changes four things.

1. **Shape and work unit.** It works over the whole base range, so the split is chosen once per base.
   - n has L digits: L = 13 at base 62 and 12 at bases 60 and 58.
   - The top P = ⌊n / b^f0⌋ has t digits; the bottom R = n mod b^k has k digits.
   - The two share o = t + k − L "key" digits K, and every n is exactly one (P, R) pair with the same key.
   - Shapes (t, k, j), where j is the number of "cross" digits checked before the full check (item 4):
     (9, 9, 4) at base 62, (8, 9, 3) at 60, (8, 8, 4) at 58.
   - At base 62 this gives 9.2×10⁸ keys. Each key holds about 89,000 tops, 908,000 bottoms and 1.04×10¹³ numbers.
2. **The pair test is bit-sliced.**
   - For each key and class, 512 tops are packed into 64 digit planes of 512 bits each.
   - The planes are folded into 11 lookup tables of 64 rows, one per group of 6 digits ("four Russians"). The
     tables take 45 KB and stay in L1.
   - A bottom's 62-bit digit mask selects one row per table. The OR of the 11 rows (5 three-input logic instructions)
     has a 0 bit exactly at the tops whose digits are disjoint from the bottom's.
   - So one bottom is tested against 512 tops with 11 loads, where the client spends one AND per pair.
3. **Tops and bottoms are built with vector code.**
   - **Tops.** A precomputed list of prefixes, filtered by a prefix certificate, gives each key about 428,000
     candidates. Eight at a time are certified exactly, using 52-bit integer limbs (AVX-512 IFMA) for P², P³ and
     the carries that bound their leading digits.
   - **Bottoms.** They come from a depth-first walk over the key digits, lowest first, so each level is shared by
     every key below it. The last key digit enters affinely, so the last step is one vectorized multiply-and-reduce
     per parent residue.
4. **Survivors are processed in vectors.**
   - A pair that passes the AND still has j cross digits to check: positions k … k+j−1 of n² and n³, which depend on
     both R and Q mod b^j (where P = Q·b^o + K).
   - Eight pairs at a time, the first cross digit is checked with gathers and small multiplies, then all j cross
     digits exactly, in double lanes.
   - The few pairs left get the full digit check, which stops at the first repeated digit.

## 2. Measurements

All runs used the same machine: 4 vCPUs of a 2.1 GHz Xeon with AVX-512 (IFMA, VBMI, VPOPCNTDQ), 48 KB L1D, 2 MB L2
and 15 GB RAM.

**The client** was built from 4c4432f with its release profile (`lto = true`, `codegen-units = 1`) and timed with
the harness [`client_basebench.rs`](client_basebench.rs).
- Per base, the harness takes 16 random fields. It times 3 slices of each field and 4 partitions of each slice,
  scales the timings up to the field, and reports total numbers over total time, on one thread.
- I ran each base twice:
  - with the default target: 4.40, 2.57 and 1.08 ×10¹² at bases 62, 60 and 58 ([logs](client_b62.txt));
  - with `RUSTFLAGS="-C target-cpu=native"`: 4.78, 2.60 and 0.97 ×10¹²
    ([logs](client_b62_native.txt)).
- The verdict table divides by the faster of the two at each base.

**This search** was timed with `keymajor … sample` on random leaf-parent nodes. The keys below a node share its
bottom walk.
- The time per key includes:
  - the key's tops, bottoms and join;
  - the node's leaf-level build, divided by the b keys that share it;
  - the level above it, also divided by b.
- Higher levels are shared by b² keys or more and are left out (under 0.1%).
- [`bench.sh`](bench.sh) runs 3 seeds × 6 nodes × 12 keys per base ([logs](bench_62.log)), and
  [`summarize.py`](summarize.py) prints the means.
- The three seeds agree within ±5%: 1.13–1.17 ×10¹⁴ at base 62, 5.45–6.06 ×10¹³ at 60 and 1.66–1.71 ×10¹³ at 58.
- Repeated runs of the same binary on this virtual machine vary by about ±8%.
- **Cross-check.** I also ran whole nodes (all 62 keys each) on one thread and timed them by the wall clock. That
  covers everything except the one-time 3 s setup. It gave 1.12×10¹⁴ ([log](bench_62_4t.log)), which matches the
  per-key accounting.
  - The 12-key samples' own wall-clock rate is lower, about 6×10¹³, because each sampled node builds its path for
    only 12 keys.

| Base | Shape (t, k, j) | Keys | Numbers/key | Tops/key | Bottoms/key | Pairs/key | Survivors/key | Time/key |
|---|---|---|---|---|---|---|---|---|
| 62 | (9, 9, 4) | 9.2×10⁸ | 1.04×10¹³ | 89,300 | 908,000 | 2.66×10⁹ | 5.5×10⁶ | 90 ms |
| 60 | (8, 9, 3) | 7.8×10⁸ | 2.08×10¹² | 29,600 | 624,000 | 6.3×10⁸ | 1.8×10⁶ | 36 ms |
| 58 | (8, 8, 4) | 1.1×10⁷ | 8.27×10¹² | 142,900 | 1,100,000 | 1.1×10¹⁰ | 6.7×10⁷ | 490 ms |

The shapes are the best of short sweeps:
- base 60: (8, 9, 3), (9, 8, 3), (8, 8, 3), (9, 9, 3) and (9, 8, 2);
- base 58: (9, 8, 3), (8, 9, 3), (8, 8, 3), (8, 8, 4), (9, 9, 3) and (9, 8, 2).

The runner-up at base 58, (9, 8, 3), reached 1.0×10¹³.

**Where the time goes at base 62**, per key, one thread.
- Times come from wall-clock and `rdtsc` counters (2.1 GHz), averaged over the three seeds.
- The AND row is the join's wall time minus its counted parts.

| Part | ms/key | Share |
|---|---|---|
| Tops: 428,000 candidates certified, 89,300 kept | 9.6 | 11% |
| Bottoms: last step of the walk, 908,000 kept | 11.7 | 13% |
| Leaf-parent build and the level above, shared by b keys | 3.3 | 4% |
| Join: building the tables | 2.2 | 2% |
| Join: the AND over 2.66×10⁹ pairs | 36.9 | 41% |
| Survivors: unpacking 5.5×10⁶ from the AND's result words | 5.8 | 6% |
| Survivors: first cross digit | 12.0 | 13% |
| All four cross digits (1.14×10⁶ pairs) | 7.3 | 8% |
| Full check (4,130 numbers) | 1.2 | 1% |
| **Total** | **90** | |

The AND works out to 15 cycles per 512 pairs (one bottom against a full block of tops), 0.029 cycles per pair. Survivor handling, including
the stages after it, costs about 10 cycles per survivor.

**Four threads.** On all four vCPUs, eight leaf-parent nodes of 62 keys each ran at 3.78×10¹⁴ numbers per second,
wall clock ([log](bench_62_4t.log)).
- That is 3.4× the one-thread rate measured the same way (1.12×10¹⁴).
- The shortfall from 4× is mostly the bottom step, which streams its parents from memory: per key it rose from 10.4
  to 13.2 ms.
- I did not run the client on four threads.

**Memory.** At base 62 the program peaks at 1.0 GB on one thread and 2.9 GB on four.
- Shared: the 8.8 million base residues and the top prefix lists.
- Per thread: the walk's lists, leaf parents and bottoms.
- The client needs about 50 MB per worker ([D5](../d5-client-join/REPORT.md)).

**How the base-62 rate grew** during this work. Each row except the last is one run, so read them as ±8%.

| Step | Numbers/s per thread | vs client |
|---|---|---|
| First key-major prototype: bottoms bit-sliced, one plane OR per digit of each top | 1.5×10¹³ | 3× |
| Four-Russians tables over 512 tops | 5.6×10¹³ | 12× |
| Word-mask records, branch-free survivor drain | 7.0×10¹³ | 15× |
| Vectorized last bottom step | 8.7×10¹³ | 18× |
| Vectorized survivor stages (first cross digit, all cross digits) | 1.0–1.1×10¹⁴ | 22× |
| Vectorized top certificates (IFMA limbs) | 1.16–1.22×10¹⁴ | 25× |
| Records written by the AND, faster full check: final benchmark, 216 keys | 1.15×10¹⁴ | 24× |

Some changes did not help, and I reverted them:
- Packing the stage-2 bottom fields into 64-bit words to halve the gathers. Stage 2 did not get faster, and the
  bottom step got slower.
- A two-phase, branch-free scalar top certificate. It reached 89 cycles per candidate, against 105 before and 37
  with IFMA vectors.
- Table groups of 5 or 8 digits instead of 6. Groups of 6 fit L1 with the fewest loads.

## 3. Correctness

[`verify.sh`](verify.sh) runs every check below; its output is [`verify.log`](verify.log).

- **Brute force on whole ranges.** A big-integer predicate decides two things for every n of the covered range:
  - whether n's pair passes the AND (top and bottom digit sets repeat-free and disjoint);
  - whether it also passes the cross digits.

  The search's survivor set must equal the first set, as a set of numbers. Its count of pairs that pass the cross
  digits must equal the size of the second set.

  | Base | Range | Shape | Survivors | Pass the cross digits |
  |---|---|---|---|---|
  | 28 | 52,260,824 – 91,068,683 | (5, 4, 2) | 31,569 | 839 |
  | 30 | 234,613,950 – 728,999,999 | (5, 4, 2) | 188,230 | 5,934 |
  | 32 | 1,073,741,824 – 3,408,917,791 | (6, 5, 2) | 102,728 | 1,729 |
  | 33 | 4,142,428,587 – 7,418,918,132 | (5, 5, 2) | 1,947,880 | 64,355 |
  | 34 | 9,007,680,316 – 16,212,852,603 | (5, 5, 2) | 2,694,935 | 90,351 |
  | 38 | 384,662,376,028 – 386,162,374,347 | (6, 5, 3) | 170,651 | 895 |

  "Covered range" means whole top blocks only; see §6.
- **Top certificates, one at a time.** The fast certificate agreed with the reference (exact digit expansion) on
  2,000,000 random P per base at bases 62, 60, 58, 38, 34 and 32, plus 1,000 P at each end of the range.
- **Vectorized tops.** For whole keys, the vectorized top list agreed exactly with the reference certificate applied
  to every candidate: 200 keys at base 62 (17.9 million tops), 300 at base 60 (8.9 million), 400 at base 58 in two shapes (51 million), and 300 each at bases 38 and 32.
  - Lanes the vector path cannot settle go to the reference code: an estimate off by more than one, or a top part
    with an extra digit.
  - So the test covers those lanes too.
- **Full check.** The fast niceness test agreed with a plain digit loop on 10⁶ random n per base at 62, 60 and 58.
  It returns true for 69 in base 10 and false for 68.

No supported base has a nice number in a range small enough to brute-force. So the end-to-end positive case is
covered in parts:
- the survivor sets, exact against brute force;
- the cross-digit counts, also exact against brute force;
- the full check, tested on 69.

## 4. Why not 100×

At base 62 the 100× target is 4.78×10¹⁴ numbers per second. A key holds 1.04×10¹³ numbers, so the budget is
**22 ms per key**. The pair test alone takes 37 ms.

- **Pairs per number are fixed by the shape, not by the code.**
  - Let ρ_t be the fraction of tops that pass their certificate and ρ_b the fraction of bottoms. Then pairs per
    number = ρ_t · ρ_b · (#root classes)/(b − 1), whatever the key size o.
  - At base 62 with (9, 9): ρ_t ≈ 0.127, ρ_b ≈ 0.061 and 2/61 classes, so 2.55×10⁻⁴ pairs per number, or 2.66×10⁹
    per key.
- **The bit-sliced AND costs about 0.03 cycles per pair.**
  - Per bottom and 512 tops it issues about 50–60 µops: 11 table-row address computations and loads, 5
    ternary-logic ops, a compare, two compress stores and bookkeeping.
  - At this core's 4–5 µops per cycle that is 12–15 cycles. The full run measures 15.
  - Even at 12 cycles the AND alone would need 30 ms per key, above the 22 ms budget.
  - With every other part free, the measured AND would allow 2.8×10¹⁴ numbers per second, 59× the client.
- **Survivors add a second floor.**
  - 2.1×10⁻³ of pairs pass the AND, and clearing one costs about 10 cycles.
  - The AND plus survivor handling come to 63 ms per key: 1.65×10¹⁴ numbers per second, or 34×. The rest (tops,
    bottoms, tables) is a further 27 ms.
- **Other shapes are slower.**
  - The shape (t, k) fixes how many numbers a key holds. Tops per key scale with b^(L−k) and bottoms per key with
    b^(L−t).
  - So certifying one more digit on one side multiplies the keys by b, and cuts the other side's list per key b-fold.
  - Measured at base 62 on one thread, with 4–16 keys per shape ([log](shapes_62.log)):

  | Shape | Numbers/key | Tops/key | Bottoms/key | Pairs per number | Survivors per pair | Rate |
  |---|---|---|---|---|---|---|
  | (9, 8, 4) | 6.5×10¹⁴ | 5,540,000 | 1,690,000 | 4.7×10⁻⁴ | 4.7×10⁻³ | 5.9×10¹³ |
  | **(9, 9, 4)**, chosen | 1.0×10¹³ | 89,300 | 908,000 | 2.6×10⁻⁴ | 2.1×10⁻³ | 1.15×10¹⁴ |
  | (9, 10, 3) | 1.7×10¹¹ | 1,457 | 447,000 | 1.3×10⁻⁴ | 8.8×10⁻⁴ | 1.25×10¹³ |

  - **(9, 10, 3): one more bottom digit.**
    - The pairs per number halve.
    - The tops per key fall to 1,457, which is 24 per class. A 512-lane block is then 5% full, and the AND costs
      0.49 cycles per pair instead of 0.03.
    - Each bottom list is still 447,000 long but now serves 62 times fewer numbers. Bottoms then cost 0.33 s per
      10¹³ numbers, against 12 ms.
    - For comparison, the chosen shape with j = 3 instead of 4 ran at 1.07×10¹⁴.
  - **(9, 8, 4): one fewer bottom digit.**
    - The pairs per number double, and so do the survivors per pair.
    - The join then takes 2.6 times as long per number. It is mostly survivor handling.
  - **The top side was not measured.**
    - (10, 9) needs tops beyond 64 bits in this program.
    - (8, 9) would hold 56 million bottoms per key. The analogous shape at base 58 ran out of memory.
    - By the same accounting, (10, 9) would certify about 428,000 top candidates for each key, which now holds 62
      times fewer numbers. That makes the top cost per number about 60 times higher, about 0.6 s per 10¹³ numbers.
  - The base-58 and base-60 sweeps agree: the best shape is the one whose lists fill the blocks, not the one with
    the longest certificates.
- **What 100× would take.**
  - A pair test that rejects most pairs without touching them. That is a set-disjointness (orthogonal vectors) join,
    with sets of about 20 and 18 digits out of 62.
  - I know of no method that beats bit-parallel enumeration by large factors at those densities.
  - Indexing the tops by a couple of their digits would skip about 18% of pairs by my estimate. It would also split
    the 512-lane blocks into smaller ones, which costs about as much as it saves.

**Base 58 gains least (15.5×).**
- Its digit sums allow 4 of 57 classes instead of 2 of 61, which doubles the pairs per number.
- Its numbers have fewer digits, so the best shape certifies fewer digits per side.
- Together, 6.6×10⁷ survivors per key come from 1.1×10¹⁰ pairs (6×10⁻³). Survivor handling then dominates its time.

## 5. Reproducing

```
cd attack/key-major-join
./verify.sh      # 3.7 minutes on 4 threads; writes verify.log
./bench.sh       # about 4 minutes; writes bench_*.log
python3 summarize.py
```

- **Requirements:** GCC with `-march=native` on a CPU with AVX-512 F/DQ/VL/BW/CD plus IFMA and VPOPCNTDQ (Ice Lake
  or newer, or Zen 4), and BMI2.
- **Client baseline:** copy [`client_basebench.rs`](client_basebench.rs) into a checkout of the client at 4c4432f.
  Its header has the commands.
- **Other modes:**
  - `keymajor b lo hi t k j all` runs every key of a range and prints any nice number it finds.
  - `topbench` times the top-certificate code paths.
  - `NOVTOPS`, `NOBATCH` and `NOVCERT` switch to the slower top paths, for comparison.

## 6. Limits

- **Sampled rates.** The rates are sampled (216 keys per base for this search, 192 partitions per base for the
  client), not complete runs of any base.
- **Range edges are not covered.** The search covers whole top blocks only. At each end of the range there is less
  than one block of b^f0 numbers it does not cover: up to 1.5×10⁷ numbers at base 62, about 10⁻¹⁵ of the range.
  A production version would check those with the plain test.
- **Not a client.** It has no work units, checkpointing or result submission.
- **Memory.** It uses gigabytes, against the client's tens of megabytes.
- **CPU support.** It needs AVX-512 with IFMA. Without it, the vector paths would need an AVX2 rewrite, and I have
  not measured the cost.
- **Other bases.** The shapes were tuned at the three bases measured. A new base needs its own short sweep with
  `sample`.

## 7. The GPU question

**Who does the public search.** The numbers below come from the public data API at
[data.nicenumbers.net](https://data.nicenumbers.net/):
- the per-user daily totals in `cache_search_rate_daily`;
- the `telemetry` each submission carries, which includes `config.gpu` and the device model.

[`fleet_share.py`](fleet_share.py) reproduces them, and its output is [`fleet_share.log`](fleet_share.log).
- **November 1 – December 2:**
  - Nice-only mode checked 6.1×10²¹ numbers. Detailed mode, the only one run on CPUs, checked 2.9×10¹⁶, about
    5×10⁻⁶ as much.
  - Three users did all the nice-only work:

  | User | Share | Hardware in their most recent nice-only submissions |
  |---|---|---|
  | demoux | 78% | AMD RX 9070 XT (Vulkan), all 3,000 sampled |
  | wp-vast-fleet | 20% | NVIDIA, all 3,000 sampled: RTX 3060 (57% of range), RTX 5060 (39%), others |
  | mayalaran | 1.4% | Apple M4 GPU (Metal), all 500 sampled |

- **Last 24 hours, to 11:00 US Eastern on December 2.**
  - All 1,863 nice-only submissions came from the single RX 9070 XT. Each was a base-62 field of 10¹⁷ numbers.
  - Together they cover 1.9×10²⁰ numbers, about 2.2×10¹⁵ per second.
  - That is about 450 single threads of the client's CPU path, or 19 threads of this search.
- No sampled nice-only submission ran on a CPU. These are samples: the most recent 3,000 or 500 per user, plus every
  submission of one day. They are not every submission of the month.

**What the GPU kernel already does.** The client's GPU join is
[`cubecl_join.rs`](https://github.com/wasabipesto/nice/blob/4c4432f/common/src/cubecl_join.rs), lines 1–40. It is
ported from an earlier design in this repository ([`overlap-join/gpu`](../../overlap-join/gpu/README.md)). It
already has most of what made this search faster than the client's CPU path:
- a branch-free AND over 32 tops at a time. It uses a digit-major copy of the tops' masks with one OR per digit of
  the bottom, as in this search's first prototype (3× on the CPU);
- tops in shared memory and bottoms in registers. The GPU's threads give it the parallelism that AVX-512 gave
  this search;
- the middle-digit prefilter fused into the walk over the AND's result, with survivors staged in shared memory;
- top certification on the device.

**What might carry over, and how much.** I estimated this from the kernel's source; I did not measure it.
- **Four-Russians tables.**
  - Per 32 tops and one bottom, the kernel loops over the bottom's roughly 18 digits (find, load, OR): about 70
    operations.
  - Tables need 11 lookups and about 5 three-input ORs: about 40.
  - So the AND gets at most about 2× faster.
  - But a 32-top chunk takes 704 words of tables against 62 words of digit planes, 11 times the shared memory. The
    kernel's comments say shared memory already limits how many blocks run at once (18.1 KiB of arrays), so the
    gain could vanish.
- **Amdahl.** On the CPU the AND was 41% of the time, with survivor handling close behind. The GPU already handles
  survivors well, so even a 2× faster AND gives well under 2× overall.
- **One digit split for the whole base.** The GPU picks its split per field. If that leaves its lists badly sized
  for the blocks, a whole-base split could help. This is the first thing I would measure.
- **IFMA tops and the affine bottom step.** These are minor. Tops were 11% of the CPU time, and GPUs have no 52-bit
  integer multiply.

Overall I would expect 1–2× from porting these ideas to the GPU kernel, and 2–3× at best if its time goes mostly
to the AND and it has shared memory to spare. Profiling the GPU kernel would settle it; I have no GPU here.

**Correction, later on December 2.** The estimate above was too low, because the whole-base split is not minor.
- I counted the client's GPU work on a production base-62 field with its own code
  ([GPU ceiling §1](../gpu-ceiling/REPORT.md#1-what-the-gpu-client-does-per-number-at-base-62)).
- Its shape, (10, 6, 2), does 0.9× this search's pair tests per number. But it does 18× more survivors, 1,600× more
  full checks, 7× more bottom entries and 29× more top candidates.
- Its pair tests run at only 3–6% of shared-memory peak, so most of its GPU time is that other work.
- A port therefore plausibly gains 3–15×. It needs work units that are digit slices of a whole base rather than
  contiguous fields.
- Pair tests cap any overlap join at about 55× the client on an RX 9070 XT.
