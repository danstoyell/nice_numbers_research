# Conjecture 1: a claimed Lean proof, by @perfperfperf

A copy of a Lean 4 proof package submitted on 23 December 2026 by the Manifold user
@perfperfperf, claiming [Conjecture 1](../../README.md#1-recover-the-last-two-labels)
("Recover the last two labels"). It is kept here unchanged so it can be cited and
checked. It has been built and kernel-checked here, and it is **accepted** as the proof of
Conjecture 1 (see [Status](#status)).

- **Original:** `https://last-two-labels-9ee919.brownnorth8.chatgpt.site/Niceness-1-Lean-494.zip`,
  retrieved 23 December 2026.
- **Archive:** [`Niceness-1-Lean-494.zip`](Niceness-1-Lean-494.zip), byte for byte as
  downloaded. SHA-256 `9ee9192e232b274ad69a7c71abf088d091a0ead2c7332715908d0330332bb1c6`.
- **Unpacked:** [`Niceness-1-Lean-494/`](Niceness-1-Lean-494/), the same files. Start with its
  [README](Niceness-1-Lean-494/README.md), [Exact.lean](Niceness-1-Lean-494/Exact.lean) and
  [GUIDE.md](Niceness-1-Lean-494/GUIDE.md).
- **Licence:** the package states none of its own. `LICENSE-upstream.txt` inside it covers
  only this repository's statement files.

## The claim

`Niceness.conjecture_one : Niceness.conj1`, with no hypotheses, against this repository's
statement files. The package says it was developed with AI assistance. It reuses estimates
from zeolite's proof of Conjecture 3
([zeolite311/Nice3-proof](https://github.com/zeolite311/Nice3-proof) at
`389b0abfb62ea62ce336d49cca235f1f6ec87302`). Thirty-nine modules are regenerated from that
checkout by `prepare.py`, so they are not in the archive.

## What has been checked here

**Built and kernel-checked here on 23 December 2026.** `lake build Audit` succeeds, `Exact.lean`
reports only `propext`, `Classical.choice` and `Quot.sound`, the submitter's `Batch.lean` replay
accepts all 494 modules, and Lean's standard `leanchecker` accepts each of the 494 modules
separately. Steps, environment, logs and limits: [`build-2026-12-23/`](build-2026-12-23/).

Checked by reading, before the build:

- The four statement files in `NicenessConjectures/` (Basic, Lemmas, Machine, Statements)
  are byte-identical to [`conjectures/lean/NicenessConjectures/`](../../lean/NicenessConjectures/)
  at commit `0fdccc5`.
- `Exact.lean` restates `conj1` in full and proves it from the final theorem.
- The 39,088 lines of Lean in the archive contain no `sorry`, `admit`, `axiom`,
  `native_decide`, `implemented_by`, `extern`, `unsafe` or `partial` declarations. They also
  contain no metaprogramming (`elab`, `macro`, `run_cmd`) and no `#eval` or IO, apart from
  the replay checker `Batch.lean`. The only options set are `maxHeartbeats`, `maxRecDepth` and
  `exponentiation.threshold`.
- The submitter's logs (`verification.log`, `exact-check.log`, `replay.log`) report that the
  build succeeds, that `#print axioms` lists only `propext`, `Classical.choice` and
  `Quot.sound`, and that all 494 modules pass a kernel replay. These are their logs, not a
  build made here.

## What it proves

The proof does not compare Q₀ and Q₁ directly. It compares each with the random-digit main
term M = |A_b|·(b−1)·b!/b^b. `Joint.finite_bounds` in `FiniteBound.lean` gives
11·M ≤ 25·Q₀, and `Joint.observed_ordinary` identifies Q₀ with the number of nice numbers
in base b. So it also shows that **every sufficiently large base 2^k with k ≥ 3 and 4 ∤ k
has a nice number**. That makes 69 not the only nice number, and there are infinitely many.
The threshold is not explicit, and no second nice number is exhibited. The last step, from
these bounds to existence, is compiled in [`corollaries/`](corollaries/) for arbitrarily large
bases: `∀ B, ∃ b ≥ B, ∃ n ≥ B` such that the base-b digits of n² and n³ use each digit once.
That file also proves `¬ conj2`, and, with `SievePos.lean`, which shows |A_b| > 0, the form
"every large enough base of the family has a nice number" (`every_large_base`).

## Status

Built and kernel-checked independently on 23 December 2026; see
[`build-2026-12-23/`](build-2026-12-23/). Accepted the same day: Conjecture 1 is marked
proved by perfperfperf in [conjectures/README.md](../../README.md#1-recover-the-last-two-labels).
