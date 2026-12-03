# Apple M4 (Metal), December 2, 2026

The [handoff](../../HANDOFF.md) run on a MacBook Air: Apple M4, 10 GPU cores, 16 GB, no fan. Rust 1.100.1, the default
build (CubeCL 0.10 through wgpu to Metal).

**The port is exact on Metal and runs base 62 at 6.31×10¹⁴ numbers per second: about 2.7× the client's whole-base
rate on the same Mac, 2.4–3.2× allowing for field-to-field spread.** That is below the 3–15× the
[GPU ceiling](../../../gpu-ceiling/REPORT.md) estimated.

## Exactness

- `nicetest: OK` ([nicetest.log](nicetest.log)).
- All 7 brute-force ranges at bases 28–45 `verify: OK` ([verify.log](verify.log)).
- Both base-62 keys `verify-keys: OK` against the CPU join, count for count ([verify_keys_62.log](verify_keys_62.log)).

## The port's rate

| Run | Keys | Rate | ms per key |
|---|---|---|---|
| 12 groups ([bench_62.log](bench_62.log)) | 744 | 6.316×10¹⁴ | 16.49 |
| 600 groups back to back, 614 s ([bench_62_sustained.log](bench_62_sustained.log)) | 37,200 | 6.315×10¹⁴ | 16.50 |

- **No thermal loss.** The first 50 groups of the sustained run average 6.32×10¹⁴, the last 50 6.29×10¹⁴. Only the
  first few groups, while the GPU clocks up, are slower (5.0–6.2×10¹⁴).
- **Where the time goes** ([profile_62.log](profile_62.log), each stage synced, ms per key): join 14.594, tops 1.545,
  leaves 0.556, check 0.372, parents 0.051. The join is 85%, as on the software driver (96%).

## The client's rate, and why its RESULT line is not it

**`client_62.log`'s RESULT line (3.91×10¹⁴) over-counts.** `client 62 1e17 1 1` loops over `0..=nf` but skips the
warm-up only when nf > 1 ([src/main.rs](../../src/main.rs), `fn client`). So it timed two fields and labelled them
one (fixed after this run: it now times exactly nf fields). Field 27596 took 511 s (1.96×10¹⁴). Field 795 is rejected by the client's leading-digit filter and took 10 ms.

**The fair baseline is a whole-base average, because the port's is one.** Each group spans every leading digit of the
base, so the port's rate already includes regions the leading digits rule out. The client gets those regions as
fields that finish in milliseconds.

- **What the client must check.**
  - [msdscan](msdscan) applies the client's own `msd_prefix_filter` (rev 4c4432f) to every 10¹⁷ field at base 62
    ([msd_scan_62.txt](msd_scan_62.txt)).
  - `has_duplicate_msd_prefix` rejects 18,147 of 95,430 fields (19%), including the whole first 5% of the base.
  - On 388 sampled live fields, `get_valid_ranges` keeps 38.7% of the numbers ([msd_sample_62.csv](msd_sample_62.csv)).
  - So the client checks 0.810 × 0.387 = 31.4% of the base.
- **Client time follows that fraction.** Nine fields were timed ([client_62.log](client_62.log),
  [client_62_seed7.log](client_62_seed7.log)):

  | Field | Seconds | Full checks | Surviving fraction | Seconds per whole field |
  |---|---|---|---|---|
  | 27596 | 511.4 | 5.76×10¹⁰ | 0.426 | 1,199 |
  | 57480 | 267.7 | 2.88×10¹⁰ | 0.191 | 1,402 |
  | 88769 | 748.6 | 7.68×10¹⁰ | 0.460 | 1,629 |
  | 18803 | 626.7 | 5.52×10¹⁰ | 0.420 | 1,492 |
  | 68361 | 642.7 | 7.06×10¹⁰ | 0.463 | 1,388 |
  | 35138 | 476.0 | 5.05×10¹⁰ | 0.384 | 1,240 |
  | 795, 13647, 74440 | 0.01 each | 0 | 0 (rejected) | |

- **The estimate.** The busy fields average 1,389 s per whole field (total seconds over total fraction). A typical field
  then takes 1,389 × 0.314 = 436 s, so the client runs 2.30×10¹⁴ numbers per second over the whole base. The
  per-field spread (1,199–1,629 s) gives 1.96–2.66×10¹⁴.
- **The spread is per field, not heat.** Time per full check runs 8.9, 9.3, 9.8, 11.4, 9.1 and 9.4 ns in run order,
  not rising steadily.

## Not explained

The public median for M4s on base-62 fields is 8.4×10¹³ (client 3.4.8, 126 fields). This Mac's busy fields ran at
1.3–3.7×10¹⁴ on rev 4c4432f. The client version, other load on those machines, or the stretch of the base they were
given could account for it. This run cannot tell which.
