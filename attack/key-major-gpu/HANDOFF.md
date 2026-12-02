# Handoff: measure the key-major GPU port on a Mac

This is for a Claude Code instance (or a person) on a Mac with an Apple GPU. The port was built
and verified on a machine without a GPU, on Mesa's software Vulkan driver. Only a real GPU can say
how fast it is. Three things to establish, all on the same Mac:

1. **The port is exact on Metal.** Its survivors must match brute force on small bases, two base-62
   keys must match a CPU join of the same keys, and the niceness check must accept 69 in base 10.
2. **The port's base-62 rate**, in numbers per second.
3. **The public client's own GPU rate at base 62** on the same Mac, for the ratio. The client runs
   unmodified, from git rev 4c4432f.

## Steps

You need a recent Rust (it was built with 1.97; run `rustup update` first), git, and about 3 GB of
free memory.

```sh
git clone -b claude/key-major-join https://github.com/danstoyell/nice_numbers_research
cd nice_numbers_research/attack/key-major-gpu
cargo build --release        # first build fetches the client crate and CubeCL 0.10: ~5 min
./bench_mac.sh               # ~40-60 min; quit other GPU-heavy apps first
```

`bench_mac.sh` writes everything to `results/<host>-<date>/`:

| File | What it holds | What to expect |
|---|---|---|
| `nicetest.log` | the GPU's exact check on base 10 and on 100,000 base-62 numbers | `nicetest: OK` |
| `verify.log` | brute-force comparisons at bases 28-45 | every line `verify: OK` |
| `verify_keys_62.log` | two base-62 keys against a CPU join (tops, bottoms, pairs, survivors, candidates) | `verify-keys: OK` |
| `bench_62.log` | the port on 12 random groups of up to 62 keys | a `RESULT b62 (9,9,4) ...` line |
| `profile_62.log` | the same on 3 groups with every kernel timed separately | a `profile (ms per key ...)` line |
| `client_62.log` | the client's GPU path on one production-size field (10^17 numbers) | a `RESULT client b62 ...` line |

## What to report back

- **The two RESULT lines, the `profile` line and the `device:` line.** The client's run prints only
  the RESULT line.
- **Any line that is not OK**, with its error text.
- Ideally, commit the `results/` folder on the branch and push it. Otherwise paste the lines into the
  conversation.

**Comparison point.** In production the client did base-62 fields of 10^17 on an Apple M4 at about
8.4×10^13 numbers per second. That is the median of 126 fields, client 3.4.8, from the public
submissions API. Your own client run is the fairer comparison, since it is the same machine.

## If something goes wrong

- **A shader fails to compile or is very slow to compile.** Rebuild with CubeCL's direct Metal compiler:
  `cargo build --release --features cubecl-metal`, then run `./bench_mac.sh` again.
- **`parent overflow` or `bottom overflow`.** A capacity guess was too small for some group. Rerun
  the bench with larger fractions, for example
  `./target/release/key_major_gpu bench 62 9 9 4 12 62 1 8 0.5 0.95`. The arguments after the seed
  are keys per launch, the parent fraction and the bottom fraction.
- **Out of memory.** Fewer keys per launch, for example
  `./target/release/key_major_gpu bench 62 9 9 4 12 62 1 4`.
- **`verify: MISMATCH`.** Stop and report it, with the lines around it. Don't change the code to
  make it pass.

## Optional extras, if time allows

- `./target/release/key_major_gpu bench 64 9 9 4 6 62 1`: base 64, the next base the public search
  will reach. Base 63 is excluded by the digit-sum condition.
- `./target/release/key_major_gpu client 62 100000000000000000 2 1`: two more client fields, for a
  steadier client rate.
