import Assembly

/-!
# Splicing the two integer cores
The integer sum is exactly a sum over all labelings of the two finite
intervals, including strings whose high positions are zero.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Finset

abbrev Positions (p : Params) (b n : ℕ) :=
  Fin (width p b n 2) ⊕ Fin (width p b n 3)


def unpack (p : Params) (b n : ℕ) :
    (Fin (b ^ width p b n 2) × Fin (b ^ width p b n 3)) ≃ (Positions p b n → Fin b) :=
  (Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem freq_sum {P : Type} [Fintype P] {b : ℕ} (w : P → Fin b) (i : Fin b) :
    Completion.freq w i = ∑ k, if w k = i then 1 else 0 := by
  rw [Completion.freq, Fintype.card_subtype]
  simp

theorem low_count {b m : ℕ} (z : Fin (b^m)) (i : Fin b) :
    (lowDigits b z.val m).count i.val = ∑ k : Fin m,
        if finFunctionFinEquiv.symm z k = i then 1 else 0 := by
  have step (r : ℕ) : (lowDigits b z.val r).count i.val =
      ∑ k ∈ range r, if dig b z.val k = i.val then 1 else 0 := by
    induction r with
    | zero => simp [lowDigits]
    | succ r ih =>
      rw [sum_range_succ, ← ih]
      simp [lowDigits, List.range_succ, List.count_cons]
  rw [step, ← Fin.sum_univ_eq_sum_range (fun k => if dig b z.val k = i.val then 1 else 0)]
  refine sum_congr rfl fun k _ => ?_
  simp only [← Fin.val_inj]
  rfl

theorem split_count (p : Params) (b n : ℕ)
    (z : Fin (b ^ width p b n 2) × Fin (b ^ width p b n 3)) (i : Fin b) :
    (rewritten p b n (z.1.val,z.2.val)).count i.val =
      exteriorCount p b n i + Completion.freq (unpack p b n z) i := by
  rw [freq_sum]
  unfold Positions
  rw [Fintype.sum_sum_type]
  simp only [rewritten, splice, exteriorCount, shell, List.count_append,
    low_count, unpack, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  omega

theorem index_valid {b : ℕ} (t : Target b) (d : ℕ) (hd : d < b) :
    index b t d = inventory b t ⟨d,hd⟩ := by
  cases t with
  | none =>
    exact (hist_count _ _).trans (List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hd))
  | some u =>
    change (if d < b then qty u.val.1 u.val.2 d else 0) = qty u.val.1 u.val.2 d
    rw [ite_eq_left hd]

theorem index_outside {b : ℕ} (t : Target b) (d : ℕ) (hd : ¬ d < b) :
    index b t d = 0 := by
  cases t with
  | none =>
    exact (hist_count _ _).trans (List.count_eq_zero_of_not_mem (fun h => hd (List.mem_range.mp h)))
  | some u =>
    change (if d < b then qty u.val.1 u.val.2 d else 0) = 0
    simp [hd]

theorem test_indicator {b : ℕ} (he : Even b) (t : Target b) (w : List ℕ)
    (hw : ∀ d ∈ w, d < b) :
    test b t w = if ∀ i : Fin b, w.count i.val = inventory b t i then factor t else 0 := by
  have hiff : histogram w = index b t ↔ ∀ i : Fin b, w.count i.val = inventory b t i := by
    constructor
    · intro h i
      rw [← hist_count, h, index_valid t i.val i.isLt]
    · intro h
      ext d
      rw [hist_count]
      by_cases hd : d < b
      · rw [index_valid t d hd]
        exact h ⟨d,hd⟩
      · exact (List.count_eq_zero_of_not_mem (fun hh => hd (hw d hh))).trans
          (index_outside t d hd).symm
  rw [← extract he t w hw, digitProduct_eq, MvPolynomial.coeff_monomial]
  simp only [hiff, mul_ite, mul_one, mul_zero]

theorem rewrite_indicator (p : Params) {b : ℕ} (hb : 2 ≤ b) (he : Even b) (n : ℕ)
    (t : Target b) (z : Fin (b ^ width p b n 2) × Fin (b ^ width p b n 3)) :
    test b t (rewritten p b n (z.1.val,z.2.val)) =
      if unpack p b n z ∈ Completion.completions (Positions p b n) (inventory b t)
        (exteriorCount p b n) then factor t else 0 := by
  rw [test_indicator he]
  · simp only [Completion.completions, mem_filter, mem_univ, true_and, split_count]
  · intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact splice_valid p hb n 2 z.1.val d h
    · exact splice_valid p hb n 3 z.2.val d h

theorem sum_words (p : Params) {b : ℕ} (hb : 2 ≤ b) (he : Even b) (n : ℕ)
    (t : Target b) (f : (Positions p b n → Fin b) → ℝ) :
    (∑ z : Fin (b ^ width p b n 2) × Fin (b ^ width p b n 3),
      f (unpack p b n z) * test b t (rewritten p b n (z.1.val,z.2.val))) =
      factor t * ∑ w ∈ Completion.completions (Positions p b n) (inventory b t)
        (exteriorCount p b n), f w := by
  let S := Completion.completions (Positions p b n) (inventory b t) (exteriorCount p b n)
  have eq : (univ.filter (fun w => w ∈ S)) = S := by ext; simp
  calc
    _ = ∑ w : Positions p b n → Fin b, if w ∈ S then factor t * f w else 0 := by
      rw [← Equiv.sum_comp (unpack p b n)]
      apply sum_congr rfl
      intro z _
      rw [rewrite_indicator p hb he n t z]
      simp only [S, mul_ite, mul_zero, mul_comm (factor t)]
    _ = _ := by rw [← sum_filter, eq, ← mul_sum]
end Niceness.Audit.Joint
