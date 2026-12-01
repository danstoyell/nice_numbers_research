/-
  Computational sanity checks of the definitions against values computed
  independently elsewhere in the repository. These use `native_decide`, which
  trusts Lean's compiler in addition to its kernel; they test the definitions,
  they are not part of any proof.

  Reference values:
  * only 69 is nice in bases 2–16 (exhaustive public searches);
  * |I₁₀| = 53 and |A₁₀| = 24 (`attack/h4-typical-coverage`, `--self-test`);
  * (Q₀, Q₁) for `(n, n²)` = (0, 9) in bases 12 and 14 (`pair_counts.cpp`, D1);
  * one pandigital cube in base 16 (`first-pass/pandigital_cubes.c`);
  * E₃(10) and E₃(12) from an independent Python implementation of the
    README's formula (it also reproduces E₃(26), E₃(27), E₃(28), E₃(30));
  * |𝒫| = b! − 2(b−1)! for pandigital splits.
-/
import NicenessConjectures.Lemmas

namespace Niceness.Checks

theorem nice_69 : Nice 10 69 := by native_decide

theorem niceList_small :
    (List.range 15).map (fun i => niceList (i + 2)) =
      [[], [], [], [], [], [], [], [], [69], [], [], [], [], [], []] := by native_decide

theorem card_I_10 : (I 10).card = 53 := by native_decide
theorem card_A_10 : (A 10).card = 24 := by native_decide

theorem Q_n_nsq_12 : Q 12 1 2 0 = 0 ∧ Q 12 1 2 1 = 9 := by native_decide
theorem Q_n_nsq_14 : Q 14 1 2 0 = 0 ∧ Q 14 1 2 1 = 9 := by native_decide

/-- In the sieve, every pair-balanced word doubles as many even labels as odd
ones, so `AtLevel` (which asks for both counts) drops no root. -/
def LevelsBalanced (b e₁ e₂ : ℕ) : Prop :=
  ∀ n ∈ sieveRoots b e₁ e₂, PairBalanced b (word b e₁ e₂ n) →
    evenDoubled b (word b e₁ e₂ n) = oddDoubled b (word b e₁ e₂ n)

instance (b e₁ e₂ : ℕ) : Decidable (LevelsBalanced b e₁ e₂) :=
  inferInstanceAs (Decidable (∀ n ∈ sieveRoots b e₁ e₂, _))

theorem levels_balanced :
    LevelsBalanced 8 2 3 ∧ LevelsBalanced 16 2 3 ∧ LevelsBalanced 12 1 2 ∧
      LevelsBalanced 14 1 2 := by native_decide

theorem P3_16 : P3 16 = 1 := by native_decide

theorem E3_10 : E3 10 = 7378371 / 6250000 := by native_decide
theorem E3_12 : E3 12 = 3157385 / 5308416 := by native_decide

theorem card_splits : (splits 6 2 4).card = 480 ∧ (splits 7 3 4).card = 3600 := by native_decide

theorem ending_13 : endingProb 13 = 8 / 13 ∧ endingModel 13 = 110 / 169 := by native_decide

/-- `commonTop` keeps shared leading digits only, capped, and only for equal lengths;
for 69 = 6·10 + 9 the forced digits are 1 and 9 and the window digit is 5. -/
theorem commonTop_examples :
    commonTop 10 3600 3699 1 = [3] ∧ commonTop 10 3600 3699 3 = [3, 6] ∧
      commonTop 10 999 1000 2 = [] ∧ forcedDigits 10 6 9 = [1, 9] ∧
      joinWindow 10 6 9 = [5] := by native_decide

/-- 69 passes every necessary condition used by the conjectures. -/
theorem sixty_nine :
    JoinPasses 10 6 9 ∧ MiddleUsesLeftover 10 69 ∧ lowHalfCount 10 69 = 5 ∧
      distinctLetters 10 69 = 10 ∧
      Nat.digits 10 69 = List.replicate 1 9 ++ List.replicate 1 6 := by native_decide

/-- Conjecture 6, constructive form, holds at the two smallest bases of ℬ:
base 8 has a root using 6 = 3·8/4 letters, and the level-3 pair-balanced root
2,162,580,180 of base 32 (from the H4 handoff) uses 26 ≥ 24. -/
theorem diverse_8 : ∃ n ∈ I 8, 3 * 8 ≤ 4 * distinctLetters 8 n := by native_decide

theorem diverse_32 : 2162580180 ∈ I 32 ∧ 3 * 32 ≤ 4 * distinctLetters 32 2162580180 := by
  refine ⟨(mem_lengthRoots (by norm_num) (by norm_num)).2 (by native_decide), by native_decide⟩

/-! ### The cost model runs as intended -/

/-- Copy the input `b` to the output list `[b]`. -/
def copyProg : RAM.Program := [.add 1 0 2, .const 0 1, .halt]

theorem copyProg_runs (b : ℕ) :
    RAM.RunsWithin copyProg [b] (3 + 2 * Nat.size b) (fun t => RAM.outputList t = [b]) := by
  refine ⟨_, _, .next _ _ _ _ _ rfl (.next _ _ _ _ _ rfl (.done _ rfl)), ?_, ?_⟩
  · simp [RAM.outputList, RAM.initState, Function.update]
  · simp [RAM.bits, RAM.initState]; ring_nf; rfl

end Niceness.Checks
