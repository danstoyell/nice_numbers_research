# Independent build of zeolite's Conjecture 3 proof, 23 December 2026

zeolite's [Nice3-proof](https://github.com/zeolite311/Nice3-proof), at commit
`389b0abfb62ea62ce336d49cca235f1f6ec87302`, was built and kernel-checked here from its
`lean/` directory, following its README. **Every step succeeded.**

## Environment

- Linux x86_64 cloud container: 4 cores, 15 GB RAM.
- Lean 4.36.0 (commit `611c117b`), installed with elan.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`), the revision
  pinned in the project's `lake-manifest.json`. Its compiled files came from the
  official Mathlib cache, so Mathlib itself was not recompiled or re-checked.

## Steps and results

| Step | Result | Log |
|---|---|---|
| `lake build Conjecture3` | Built successfully: 4,236 jobs in 7 minutes, no errors, no `sorry` | [`lake-build.log`](lake-build.log) |
| `lake env lean Check.lean` | `Niceness.C3.Cost.Mid.conjectureThree : conj3`, depending only on `propext`, `Classical.choice` and `Quot.sound`. The expanded statement in `Check.lean` also typechecks. | [`check.log`](check.log) |
| Lean's standard `leanchecker` on each of the 43 modules, three at a time | 43 accepted, 0 failed | [`leanchecker.log`](leanchecker.log) |

## Statement check

The project copies the definitions into `Nice3.lean` instead of importing this
repository's statement files. Its `compare.py` fetches them from GitHub; the same
comparison was run offline here against
[`conjectures/lean/NicenessConjectures/`](../../../lean/NicenessConjectures/), both at
commit `e0974924` and at the current head:

- `Basic.lean` lines 15–85: identical except the doc comment on `I_b` (line 81).
- `Statements.lean` lines 36–59 (`cubeMiddle`, `cubeExterior`, `MiddleUsesLeftover`,
  `conj3`): identical.

The lines of `Basic.lean` left out of the comparison (`niceList`, `Q` and the level
definitions) are not used by `conj3`.

## What this does not cover

- `leanchecker` trusts the cached Mathlib files; a full `--fresh` re-check was not run.
- The project imports specific Mathlib modules rather than all of Mathlib, so its
  copies of the definitions are elaborated in a slightly different context from the
  statement files. They match line for line, but the two were not compared as Lean
  terms.

The logs are lake's console output, with progress-line control characters removed.
