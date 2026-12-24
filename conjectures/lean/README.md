# The niceness conjectures in Lean

All twelve conjectures of [../README.md](../README.md) stated in Lean 4 with
Mathlib. Each is a `Prop`-valued definition `Niceness.conjN`, so settling
conjecture N means proving `conjN` or `¬ conjN`. There is no `sorry` anywhere.
Seven have since been proved elsewhere and checked against these unmodified
files (see the table):
- `conj7` and `conj11`, by zeolite on 2 December 2026;
- `conj10`, by wasabipesto, checked here on 11 December 2026;
- `conj5` and `conj6`, by wasabipesto, checked here on 12 December 2026, and
  `conj6constructive`, by wasabipesto, on 16 December 2026;
- `conj3`, by zeolite on 22 December 2026, rebuilt here on 23 December;
- `conj1`, by perfperfperf on 23 December 2026, built here the same day.

`conj2` is disproved as posed, in Lean: `not_conj2 : ¬ Niceness.conj2`, compiled on
24 December 2026 on top of perfperfperf's `conj1` package; see the note below.

wasabipesto also has a second proof of `conj7`. `conj8` and `conj9` are
settled by wasabipesto's exhaustive counts, which are not Lean proofs.

## Build

```sh
cd conjectures/lean
lake exe cache get   # prebuilt Mathlib, about 5 minutes
lake build           # about 2 minutes, most of it the checks
```

Pinned to Lean v4.36.0 and Mathlib v4.36.0. This is separate from
[research/lean](../../research/lean/), which uses Lean core only.

## Layout

| File | Contents |
|---|---|
| `Basic.lean` | Digits, niceness, the root sets I_b and A_b, the family ℬ, pair-balanced roots and Q_j |
| `Machine.lean` | The cost model for conjectures 2, 4 and the constructive form of 6 |
| `Statements.lean` | `conj1` … `conj12`, plus `conj6constructive` |
| `Lemmas.lean` | Proofs that the definitions mean what they say (see below) |
| `Checks.lean` | Computations of the definitions against values found elsewhere in the repo |

## Where the statements are

| # | Conjecture | Lean | Notes |
|---:|---|---|---|
| 1 | Recover the last two labels | `conj1` | Written as Q₁ ≤ m(m−1)·Q₀, avoiding division. **Proved**: `Niceness.conjecture_one` in [submissions/1-perfperfperf](../submissions/1-perfperfperf/), built here ([logs](../submissions/1-perfperfperf/build-2026-12-23/)) |
| 2 | Beat meet-in-the-middle | `conj2` | Uses the cost model. **Disproved as posed**: `not_conj2` in [submissions/1-perfperfperf/corollaries](../submissions/1-perfperfperf/corollaries/); see the note below |
| 3 | Middle uses the leftover alphabet | `conj3` | `MiddleUsesLeftover`. **Proved**: `Niceness.C3.Cost.Mid.conjectureThree` in [zeolite311/Nice3-proof](https://github.com/zeolite311/Nice3-proof), rebuilt here ([logs](../submissions/3-zeolite/build-2026-12-23/)) |
| 4 | Subquadratic join | `conj4` | Uses the cost model; `JoinPasses`, `JoinInput` |
| 5 | k-nice numbers in a fixed base | `conj5` | `KNice`, `KFeasible`. **Proved**: `Conj5.conj5_holds` in [F5/conj5](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/F5/conj5), with b₀ = 4096 |
| 6 | Atypically diverse roots | `conj6`, `conj6constructive` | **`conj6` proved**: `Conj6.conj6_holds` in [LEAN610/conj6](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/LEAN610/conj6), with θ = 0.633 and b ≥ 2^100. **`conj6constructive` proved**: `Conj6Full.conj6constructive` in [F6FULL/conj6full](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/F6FULL/conj6full) |
| 7 | Pandigital Fourier structure | `conj7` | `splits`, `splitFourier`, `phasesOutside`. **Proved**: [zeolite311/Nice7-proof](https://github.com/zeolite311/Nice7-proof); also [LEAN7/pkg](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/LEAN7/pkg) |
| 8 | Last two labels for (n, n²) | `conj8` | The same `Q` with exponents (1, 2). True by exhaustive count, not a Lean proof: [C8](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/C8/README.md) |
| 9 | Pandigital cube counts | `conj9` | E₃ as an exact rational. True by exhaustive count, not a Lean proof: [CUBE](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/CUBE/README.md) |
| 10 | Balance of the alphabet halves | `conj10` | **Proved**: `Conj10.conj10_holds` in [LEAN610/conj10](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/LEAN610/conj10), with c = 1/8 and b ≥ 2^80000 (Lean v4.36.0, standard axioms only) |
| 11 | Collision-free endings | `conj11` | exp(o(p)) as ε-bounds on both sides. **Proved**: [zeolite311/Nice11-proof](https://github.com/zeolite311/Nice11-proof) |
| 12 | Two constant runs | `conj12` | |

## What the definitions are checked against

**Proved** (`Lemmas.lean`; only Lean's standard axioms):
- The root sets are cut out of explicit ranges. `mem_lengthRoots`,
  `mem_sieveRoots`, `mem_cubeRange`, `mem_P3_range`, `mem_N3_range` and
  `mem_splits` prove that no root meeting the defining condition falls
  outside its range.
- Every nice number lies in A_b (`Nice.mem_A`), so the digit-sum sieve is
  sound. `niceList b` lists exactly the nice numbers (`mem_niceList`).
- 1-nice is nice (`kNice_one_iff`).

**Computed** (`Checks.lean`; these use `native_decide`, which also trusts
Lean's compiler, so they test the definitions and prove nothing else):

| Check | Value | Reference |
|---|---|---|
| Nice numbers in bases 2–16 | only 69 | Public exhaustive searches (bases 17–21 were also evaluated once, outside the checks file) |
| \|I₁₀\|, \|A₁₀\| | 53, 24 | The handoff's `--self-test` |
| (Q₀, Q₁) for (n, n²), bases 12 and 14 | (0, 9), (0, 9) | `pair_counts.cpp` and D1 |
| Sieve roots doubling unequal numbers of even and odd labels (bases 8, 16; (n, n²) at 12, 14) | none | The README's argument; see note 6 below |
| P₃(16) | 1 | `pandigital_cubes.c` (P₃(17) = 7 was also evaluated once) |
| E₃(10), E₃(12) | exact rationals | An independent Python implementation, which also gives E₃(26) = 384.3 and E₃(27), E₃(28), E₃(30) = 112.03, 1,728.83, 497.29 as in the README |
| \|𝒫\| for (b, s, c) = (6, 2, 4), (7, 3, 4) | 480, 3600 | b! − 2(b−1)! |
| P₁₃ and its model value | 8/13 and 110/169 | Direct count |
| 69 against the join, middle-third, balance and two-run conditions | passes all | 69 is nice, so it must pass them |
| Diverse roots for the constructive form of 6 | witnesses at b = 8 and 32 | The base-32 root 2,162,580,180 from the handoff |
| A three-instruction program | runs and costs as defined | `copyProg_runs`, proved without `native_decide` |

## The cost model

Conjectures 2 and 4 bound running time in bit operations, and the
constructive form of 6 asks for `poly(b)` time. Mathlib has no standard
model that fits:
- Turing-machine time can square the cost of a random-access algorithm. That
  would change the exponent in conjecture 2.
- Circuits are non-uniform. For each fixed base the answer is a finite list
  that a circuit could simply output.

`Machine.lean` therefore defines a random-access machine on natural-number
cells with **logarithmic cost**:
- A program is one fixed list of instructions: constants, the four
  operations plus remainder, indirect load and store, and conditional jumps.
- Every instruction costs 1 plus the bit lengths of the values and run-time
  addresses it touches.
- Multiplication and division are charged linearly. This undercharges them
  by at most a polylogarithmic factor, which none of the conjectures can see.
- Packing many values into one cell gains nothing, because cost scales with
  bit length.

## Review notes

I wrote these statements and reviewed them against the README line by line.
The points below are decisions a reader should check, and the problems the
review found.

**Fixed in the README and the PDF.**
1. **Conjecture 9's target sum.** The README gave E₃(27) + E₃(28) + E₃(30) =
   2,338.1, the sum of the rounded terms. The exact value is 2,338.16. The
   Lean statement uses the exact rationals, so the window [0.9, 1.1] is
   unaffected.

**Disproved as posed.**
- **Conjecture 2 (23 December 2026).** `conj2` requires the program to output
  every nice number, `RAM.outputList t = niceList b`. perfperfperf (Manifold)
  disproved it in writing: in the bases 2^(4t+1) there are at least
  b^((1−o(1))L) nice numbers, and each listed number costs at least one step.
  Both halves are now in Lean, in perfperfperf's package for `conj1`:
  `not_conj2_of_growth` is the output step, and the proof of `conj1` contains
  a count of at least 11/25 of the random-digit prediction in every large base
  of ℬ. `not_conj2` in [submissions/1-perfperfperf/corollaries](../submissions/1-perfperfperf/corollaries/)
  joins them, and passes a fresh kernel replay that includes Mathlib. `conj2`
  is left as posed. The better-posed
  version asks for one nice number or a correct report of none. It is not in
  the statement files and has not been compiled; in Lean it would read

  ```lean
  def conj2find : Prop :=
    ∃ ε : ℝ, 0 < ε ∧ ∃ p : RAM.Program, ∃ g : ℕ → ℝ,
      g =o[atTop] (fun b => (rootLen b : ℝ)) ∧
      ∀ b : ℕ, 2 ≤ b →
        RAM.RunsWithin p [b] ((b : ℝ) ^ ((1 / 2 - ε) * rootLen b + g b))
          (fun t => (RAM.outputList t = [] ∧ niceList b = []) ∨
            ∃ n ∈ niceList b, RAM.outputList t = [n])
  ```

**Interpretations the README leaves open.**

2. **Conjecture 2 is implied by uniqueness.** If 69 is the only nice number,
   the program "output [69] if b = 10, else nothing" satisfies `conj2`. The
   English statement has the same property. A proof must establish
   correctness for every base, so an algorithm checked only up to base 125
   does not settle it.
3. **Conjecture 4's window.** The README asks that the forced digits be
   "distinct from" the s window digits. The Lean statement reads this
   literally: no forced digit appears in the window, but window digits may
   repeat among themselves. Requiring the window to be internally distinct as
   well gives a different, equally sensible problem.
4. **Conjecture 5's feasibility** is read jointly: some root meets the length
   condition and the digit-sum condition at once. Reading them separately
   would be weaker.
5. **Conjecture 6, constructive form.** The README says "for b ∈ ℬ", so the
   Lean statement covers every b ∈ ℬ, not only large ones. Witnesses exist at
   b = 8 and b = 32 (checked). The non-constructive form says "sufficiently
   large admissible b", as the README does.
6. **Levels of pair-balanced roots.** `AtLevel b j` requires j pairs to
   double their even label **and** j pairs to double their odd label. The
   README says the digit-sum rule forces these counts to be equal. The
   argument: a pair-balanced word has digit sum b(b−1)/2 + o − e, so the sieve
   gives o ≡ e mod (b−1), and |o − e| ≤ b/2 < b−1. So requiring both counts
   drops no root of A_b; the checks confirm this on small bases.
7. **Conjecture 7 at small bases.** It quantifies over every b ≥ 2. This is
   equivalent to quantifying over large b only: raising c₀ above a threshold
   B makes the arc cover the whole circle for every b ≤ B. It matters
   because small bases have degenerate cases. At b = 3, |𝒫| = 2 and |F| = 1
   on a whole line of frequencies.
8. **Conjecture 11** writes P_p = model·exp(o(p)) as: for every ε > 0,
   eventually e^{−εp} ≤ P_p / model ≤ e^{εp}. In particular P_p > 0 for large p.

**Mechanical choices.**
- Digit lists are least significant first (Mathlib's convention). This is
  why conjecture 12's run of c comes first.
- Conjectures 1, 3 and 10 range over ℬ; 6 over admissible bases; 2 and 4
  over every b ≥ 2. These follow the README.
- The `1 +` in conjecture 4's bound only keeps the bound positive when both
  lists are empty.

**Not checked.**
- The definitions of Q_j, E₃ and the join have not been evaluated at the
  bases the conjectures actually concern (24–30, 2ᵏ ≥ 32). That needs the
  repo's C and C++ counters, not Lean.
- Whether the cost model is the right one is a judgement call; see above.
