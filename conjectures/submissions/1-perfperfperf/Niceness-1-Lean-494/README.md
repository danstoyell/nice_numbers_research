# Recover the last two labels

**Conjecture 1 is true.** The proof closes the published Lean proposition `Niceness.conj1` for all sufficiently large bases in `Niceness.powTwoFamily`. It gives no practical numerical cutoff. This archive concerns Conjecture 1 alone.

Start with [Exact.lean](Exact.lean). The proof in [Joined.lean](Joined.lean) ends with

```lean
theorem conjecture_one : Niceness.conj1 :=
  Audit.of_strips Audit.StripLayout.strips
```

Inside namespace `Niceness`, this term has no hypotheses. [Exact.lean](Exact.lean) checks a separate declaration whose type writes out the quantifiers and both counts. [exact-check.log](exact-check.log) records the result. The end of [verification.log](verification.log) shows the final theorem and the expanded version with their axiom reports. Both use only `propext`, `Classical.choice` and `Quot.sound`.

See [GUIDE.md](GUIDE.md) for the argument, including why the factor of four is essential. Earlier reduction lemmas throughout the code have explicit hypotheses. The final proof supplies them. Some module comments and supporting notes describe the state of those reductions when written. Only the import closure of the final audit is part of the build.

## Reproduction

Use Lean 4.36.0 (see `lean-toolchain`), the pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Python 3, Git and Bash. Begin in the unpacked archive. The scripts use 39 derived modules from [Zeolite's Conjecture 3 project](https://github.com/zeolite311/Nice3-proof/tree/389b0abfb62ea62ce336d49cca235f1f6ec87302/lean). These are regenerated from a pinned checkout. Their contents are covered by the source manifest. No theorem asserting Conjecture 3 is assumed.

```bash
git -c core.autocrlf=false clone https://github.com/zeolite311/Nice3-proof.git ../Nice3-proof
git -C ../Nice3-proof checkout 389b0abfb62ea62ce336d49cca235f1f6ec87302
python3 prepare.py ../Nice3-proof/lean
python3 verify.py
lake exe cache get
lake build Audit
lake env lean Exact.lean
lake env lean --run Batch.lean modules.txt
```

If the pinned checkout is already available, skip the two Git commands and pass the path to its `lean` directory to `prepare.py`. Preserve Unix line endings. Current Linux and macOS environments with elan are suitable. On Windows a Linux environment such as WSL can be used.

For a memory-constrained machine, replace the last three commands with `lake env bash build-serial.sh`. This compiles every module into a new directory in dependency order and runs the replay. A full compile is substantial. There are 494 modules, including the original definitions, with 100,462 lines of Lean in total.

## What the checks establish

* `verify.py` checks the archive hashes, the generated modules, the official files' Git blob IDs, the proof import graph, the recorded axiom reports and the replay list. It also tests a finite base-eight combinatorial example. The proof is checked by Lean.
* `Audit.lean` imports the exact theorem and emits the intermediate and final reports. The recorded source compilation was incremental. No precompiled project binaries are included.
* `Batch.lean` starts with Mathlib and replays the project declarations into the Lean kernel in order. It rejects any new axiom. As in Lean's own replay code, implementation declarations marked unsafe or partial are outside the logical replay. The log counts them separately. The replay uses Lean's kernel again, so it provides a check on the assembled proof objects with the same trusted foundation.
* `bash replay.sh` is an additional, slower option after the Lake build. It invokes the standard `leanchecker` separately for each module against its imports. The included `replay.log` comes from the single-process batch check.
* `checks/` contains optional small examples. The eventual inequality uses no finite enumeration as a substitute for an asymptotic result.

## Provenance

The official [Conjecture 1 page](https://niceness.sidequests.space/1/) links to [Dan Stoyell's statement files](https://github.com/danstoyell/nice_numbers_research/tree/main/conjectures/lean/NicenessConjectures). The four imported files in that directory were compared byte for byte with that repository on December 23, 2026. The MIT license is included as `LICENSE-upstream.txt`. The pinned source extraction scripts and notes under `scripts/` and `notes/` document the reuse of Zeolite's earlier work. The proof was developed with AI assistance.
