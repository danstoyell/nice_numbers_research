import UpperSlopeMass

/-!
# Pooling bounds from retained cells

This form takes the exceptional d out of the positive-shift sum and
charges the exceptional m within each other d. No boundary estimate
is needed on either exceptional set.
-/
namespace Niceness.Audit.UpperSlope
open Finset
open scoped Classical
noncomputable section

variable {R W P : ℕ} {m : ℕ → ℕ} {ε : ℝ}

theorem Selection.approx_all (h : Selection R W P m) (rl : 1000≤R)
    (wp : 0<W) (base : P=W*R^210) (a : ℕ) {y : ℕ} (hy : y < W) :
    ∃ z : ℤ, |6*(m a:ℝ)*(W*a+y:ℕ)/P-z| ≤ 2/(R:ℝ)^100 := by
  obtain ⟨z,hz⟩ := h.approx a
  have rp : 0<R := by omega
  have u : 6*(m a:ℝ)*y/P ≤ 1/(R:ℝ)^100 := by
    rw [base,Nat.cast_mul,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have p : 6*m a*y*R^100 ≤ W*R^210 := by
      calc
        _ ≤ R*R^100*W*R^100 := by
          have := h.cap a
          have : 6 ≤ R := by omega
          gcongr
        _ = W*R^201 := by ring
        _ ≤ _ := Nat.mul_le_mul_left W (Nat.pow_le_pow_right rp (by decide))
    exact_mod_cast p
  refine ⟨z,?_⟩
  rw [Nat.cast_add,mul_add,add_div,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 6*(m a:ℝ)*y/P)]
  exact (add_le_add hz u).trans_eq (by ring)

theorem Selection.pool (h : Selection R W P m) (rl : 1000≤R)
    (wp : 0<W) (base : P=W*R^210) (ep : 0 ≤ ε)
    (F : ℕ → ℕ → ℝ) (cap : ∀ d ∈ (range (R^25)).erase 0, ∀ a ∈ range (R^210), F d a ≤ 2*W)
    (good : ∀ d ∈ range (R^25), R^20 ≤ d → ¬R ∣ d → ∀ a ∈ range (R^210),
      ¬ R ∣ m a → F d a ≤ W*ε) :
    (∑ d ∈ (range (R^25)).erase 0, ∑ a ∈ range (R^210), F d a)
      ≤ ((R^25:ℕ):ℝ) * P * (ε + 1028/R) := by
  have rp : 0<R := by omega
  let D := (range (R^25)).erase 0
  let A := range (R^210)
  let X := fun d : ℕ => if d < R^20 ∨ R ∣ d then (1:ℝ) else 0
  let Y := fun a : ℕ => if R ∣ m a then (1:ℝ) else 0
  have x : ∑ d ∈ D, X d ≤ 2*((R^25:ℕ):ℝ)/(R:ℝ) := by
    apply le_trans _ (discard_d rp)
    unfold X
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  have y : ∑ a ∈ A, Y a ≤ 512*((R^210:ℕ):ℝ)/(R:ℝ) := by
    unfold Y
    rw [sum_boole]
    exact h.discard_bound rl wp base
  have row (d : ℕ) (hd : d ∈ D) : ∑ a ∈ A, F d a ≤
      P*ε + 2*W*(512*((R^210:ℕ):ℝ)/(R:ℝ)) + 2*P*X d := by
    have t (a : ℕ) (ha : a ∈ A) :
        F d a ≤ W*ε + 2*W*Y a + 2*W*X d := by
      unfold X Y
      split_ifs with ym xd xd
      · linarith [cap d hd a ha,show 0 ≤ (W:ℝ)*ε by positivity]
      · linarith [cap d hd a ha,show 0 ≤ (W:ℝ)*ε by positivity]
      · linarith [cap d hd a ha,show 0 ≤ (W:ℝ)*ε by positivity]
      simp only [mul_zero,add_zero]
      exact good d (mem_of_mem_erase hd) (le_of_not_gt (not_or.mp xd).1) (not_or.mp xd).2 a ha ym
    apply (sum_le_sum t).trans
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have c : A.card = R^210 := card_range _
    rw [c,base,Nat.cast_mul,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left y (by positivity : 0≤2*(W:ℝ))]
  apply (sum_le_sum row).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have dc : (D.card:ℝ) ≤ ((R^25:ℕ):ℝ) :=
    Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans_eq (card_range _))
  apply (add_le_add (mul_le_mul_of_nonneg_right dc
    (show 0 ≤ P*ε + 2*W*(512*((R^210:ℕ):ℝ)/(R:ℝ)) by positivity))
    (mul_le_mul_of_nonneg_left x (by positivity : 0≤2*(P:ℝ)))).trans_eq
  rw [base,Nat.cast_mul]
  ring

end
end Niceness.Audit.UpperSlope
