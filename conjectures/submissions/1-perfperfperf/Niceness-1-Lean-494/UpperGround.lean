import UpperCompare

/-! # Removing linearization under a weighted sum of norms -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R W T n : ℕ} {τ : ℝ} {w : ℕ → ℝ}

theorem ground_one {F G : ℕ → ℤ → ℂ} (rp : 0 < R) (wp : ∀ i, 0 ≤ w i)
    (h : ∀ z ∈ range R, Near W w τ n (fun y => F y z) (fun y => G y z)) :
    (∑ y ∈ range W, w y * ‖∑ z ∈ range R, F y z‖) ≤
    R * (∑ y ∈ range W, w y * magAE R (G y)) + R * (n*(3072*τ*W)) := by
  rw [← sub_le_iff_le_add']
  rw [mul_sum,←sum_sub_distrib]
  have a := sum_le_sum (s:=range R) (fun z hz => (h z hz).cost)
  rw [sum_comm, sum_const,card_range,nsmul_eq_mul] at a
  apply le_trans _ a
  apply sum_le_sum
  intro y _
  simp only [magAE,mul_left_comm (R:ℝ) (w y),mul_div_cancel₀ _ (show (R:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr rp.ne'),
    ← mul_sub, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (wp y)
  apply (norm_sub_norm_le _ _).trans
  rw [← sum_sub_distrib]
  exact norm_sum_le _ _

theorem swap3 (w : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ y ∈ range W, w y * (∑ j ∈ range T, ∑ i ∈ range T, F y j i)) =
    (∑ j ∈ range T, ∑ i ∈ range T, ∑ y ∈ range W, w y * F y j i) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

theorem ground {F G : ℕ → ℕ → ℕ → ℤ → ℂ} (rp : 0 < R) (wp : ∀ i, 0 ≤ w i)
    (h : ∀ j ∈ range T, ∀ i ∈ range T, ∀ z ∈ range R,
      Near W w τ n (fun y => F y j i z) (fun y => G y j i z)) :
    (∑ y ∈ range W, w y * (∑ j ∈ range T, ∑ i ∈ range T, ‖∑ z ∈ range R, F y j i z‖)) ≤
    R * (∑ y ∈ range W, w y * (∑ j ∈ range T, ∑ i ∈ range T, magAE R (G y j i))) +
      (T:ℝ)^2*R*(n*(3072*τ*W)) := by
  rw [swap3 w (fun y j i => ‖∑ z ∈ range R, F y j i z‖),
    swap3 w (fun y j i => magAE R (G y j i))]
  have a := sum_le_sum (s:=range T) fun j hj => sum_le_sum (s:=range T) fun i hi =>
    ground_one (F:=fun y => F y j i) (G:=fun y => G y j i) rp wp (h j hj i hi)
  apply a.trans_eq
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  ring

end Niceness.Audit.Upper
