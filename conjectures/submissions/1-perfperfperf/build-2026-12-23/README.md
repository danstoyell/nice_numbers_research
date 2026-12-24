# Independent build of the Conjecture 1 package, 23 December 2026

The package in [`../Niceness-1-Lean-494/`](../Niceness-1-Lean-494/) was built and
kernel-checked here, following its README. **Every step succeeded.**

## Environment

- Linux x86_64 cloud container: 4 cores, 15 GB RAM.
- Lean 4.36.0 (commit `611c117b`), installed with elan.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`). Its compiled
  files came from the official Mathlib cache (`lake exe cache get`), so Mathlib itself
  was not recompiled or re-checked.
- zeolite's [Nice3-proof](https://github.com/zeolite311/Nice3-proof), cloned and checked
  out at `389b0abfb62ea62ce336d49cca235f1f6ec87302`.

## Steps and results

| Step | Result | Log |
|---|---|---|
| `python3 prepare.py ../Nice3-proof/lean`, which regenerates 39 modules | Ran; the scripts check the SHA-256 of each source file | — |
| `python3 verify.py` | Checked 527 file digests, 494 replayed modules and 120 axiom reports | — |
| `lake build Audit` | Built successfully: 19,238 jobs in 12.5 minutes, no errors, no `sorry` | [`lake-build.log`](lake-build.log) |
| `lake env lean Exact.lean` | `last_two_labels : Niceness.conj1` and its expanded form; both depend only on `propext`, `Classical.choice` and `Quot.sound` | [`exact.log`](exact.log) |
| `lake env lean --run Batch.lean modules.txt` (the submitter's replay checker) | Replayed 494 modules and 17,379 safe declarations over Mathlib, the same count as the submitter's log | [`batch-replay.log`](batch-replay.log) |
| Lean's standard `leanchecker` on each of the 494 modules (`replay.sh`, run three at a time) | 494 accepted, 0 failed | [`leanchecker.log`](leanchecker.log) |

The four statement files in `Niceness-1-Lean-494/NicenessConjectures/` were compared
byte for byte with [`conjectures/lean/NicenessConjectures/`](../../../lean/NicenessConjectures/)
and are identical.

The 39 modules generated from zeolite's sources were compiled and kernel-checked as
part of this package. zeolite's own Conjecture 3 project was also rebuilt; see
[`../../3-zeolite/build-2026-12-23/`](../../3-zeolite/build-2026-12-23/).

## What this does not cover

- `leanchecker` checks each module against its imports and trusts the cached Mathlib
  files. A later fresh replay of everything from Lean core up, through Mathlib and the
  modules that `conjecture_one` needs, was accepted on 24 December 2026; see
  [`../corollaries/`](../corollaries/).
- Lean confirms the formal statement `conj1` is proved. Whether `conj1` says what
  Conjecture 1 is meant to say depends on this repository's own statement files.
- No theorem in the package states that nice numbers exist. The package's README
  argues it follows from the intermediate bounds (`Joint.finite_bounds`,
  `Joint.observed_ordinary`), but every stage of the proof concludes `conj1`, which
  alone does not force a nice number to exist.

The logs are lake's console output, with progress-line control characters removed.
