import NicenessConjectures.Lemmas

/-!
An output-size lower bound for the RAM used in Conjecture 2.

Each positive output has to occupy its own cell. On input `[b]` those
cells start at zero, including in the case where cell 0 already happens
to contain the required output length.
-/

namespace Niceness.Audit

open RAM

/-- One instruction costs at least one and changes at most one memory cell. -/
private theorem step_writes_one {p : Program} {s t : State} {c : ℕ}
    (hs : step p s = some (t, c)) :
    1 ≤ c ∧ ∃ d : ℕ, ∀ i, i ≠ d → t.mem i = s.mem i := by
  unfold step at hs
  split at hs <;> simp only [arith, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
  all_goals
    rcases hs with ⟨rfl, rfl⟩
    refine ⟨by omega, ?_⟩
    first
    | exact ⟨_, fun _ hi => Function.update_of_ne hi _ _⟩
    | exact ⟨0, fun _ _ => rfl⟩

/-- The cells that change in a halting run are covered by a set of size at most its cost. -/
theorem run_write_bound {p : Program} {s t : State} {c : ℕ}
    (hrun : RunsTo p s t c) :
    ∃ A : Finset ℕ, A.card ≤ c ∧ ∀ i, i ∉ A → t.mem i = s.mem i := by
  induction hrun with
  | done s _ => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | next s s' t c c' hs _ ih =>
    obtain ⟨hc, d, hd⟩ := step_writes_one hs
    obtain ⟨A, hcard, hA⟩ := ih
    refine ⟨insert d A, ?_, ?_⟩
    · have := Finset.card_insert_le d A
      omega
    · intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      exact (hA i hi.2).trans (hd i hi.1)

/-- A list of nonzero entries on a single-cell input costs at least its length. -/
theorem output_length_le_cost {p : Program} {t : State} {b c : ℕ}
    (hrun : RunsTo p (initState [b]) t c) (hz : 0 ∉ outputList t) :
    (outputList t).length ≤ c := by
  obtain ⟨A, hcard, hmem⟩ := run_write_bound hrun
  have hc : (Finset.range (t.mem 0)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun i => i + 1)
    · intro i hi
      by_contra hnot
      have hi0 : t.mem (i + 1) = 0 := by
        simpa [initState, List.getD_cons_succ] using hmem (i + 1) hnot
      apply hz
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), hi0⟩
    · intro i _ j _ he
      exact Nat.add_right_cancel he
  simpa [outputList] using hc.trans hcard

/-- This cost bound requires no estimate for how many nice roots exist. -/
theorem niceList_length_le_cost {p : Program} {t : State} {b c : ℕ}
    (hb : 2 ≤ b) (hrun : RunsTo p (initState [b]) t c)
    (hout : outputList t = niceList b) : (niceList b).length ≤ c := by
  rw [← hout]
  apply output_length_le_cost hrun
  rw [hout]
  intro hz
  have hp : Pandigital b (word b 2 3 0) := (mem_niceList hb).mp hz
  have hl := hp.length_eq
  simp [word] at hl
  omega

/-- A lower bound on the count along any unbounded sequence suffices to rule out
the cost asserted in Conjecture 2. -/
theorem not_conj2_of_growth
    (h : ∀ B : ℕ, ∃ b ≥ B, (b : ℝ) ^ ((3 / 4 : ℝ) * rootLen b) ≤ (niceList b).length) :
    ¬conj2 := by
  rintro ⟨ε, hε, p, g, hg, hrun⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (hg.def (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨b, hb, hlarge⟩ := h (max B 2)
  have hb2 : 2 ≤ b := (le_max_right B 2).trans hb
  have hg' := hB b ((le_max_left B 2).trans hb)
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hg'
  have hgub : g b ≤ 1 / 4 * (rootLen b : ℝ) := (le_abs_self _).trans hg'
  have hL : 0 < rootLen b := by unfold rootLen; omega
  have hL' : 0 < (rootLen b : ℝ) := by exact_mod_cast hL
  have hexp : (1 / 2 - ε) * rootLen b + g b < (3 / 4 : ℝ) * rootLen b := by
    linarith [mul_pos hε hL']
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨t, c, hr, hout, htime⟩ := hrun b hb2
  have hcost : ((niceList b).length : ℝ) ≤ c := by
    exact_mod_cast niceList_length_le_cost hb2 hr hout
  exact (Real.rpow_lt_rpow_of_exponent_lt hb1 hexp).not_ge
    (hlarge.trans (hcost.trans htime))

end Niceness.Audit
