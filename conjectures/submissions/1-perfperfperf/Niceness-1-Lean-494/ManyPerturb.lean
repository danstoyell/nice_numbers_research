import ManyAngles

/-! # Centered square and cube tests for the paired window -/
noncomputable section
namespace Niceness.Audit.Many
open Finset

variable {I : Type} [Fintype I] {P Q F U D A : ℝ} {j : ℕ} {u C : I → ℝ}

theorem paired_gap (hj : j = 2 ∨ j = 3) (hp : 0 < P) (hq : 0 < Q)
    (hu : 0 ≤ U) (hu' : ∀ i, |u i| ≤ U) (hc : ∑ i, |C i| ≤ F/P^2)
    (h₂ : j = 2 → 6*F*U*Q ≤ P) (h₃ : j = 3 → 2*F*Q ≤ P) :
    |perturb j u 0 C| ≤ 1/(2*(P*Q)) := by
  rcases hj with rfl|rfl
  · simp only [perturb,ite_true,Pi.zero_apply,zero_add]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ i, 3*|C i| * U)
    · apply sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact mul_le_mul_of_nonneg_left (hu' i) (by positivity)
    rw [←sum_mul,←mul_sum]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)) hu).trans
    field_simp
    linarith only [h₂ rfl]
  · simp only [perturb,show (3:ℕ) ≠ 2 by decide,ite_false]
    apply (abs_sum_le_sum_abs _ _).trans (hc.trans _)
    field_simp
    linarith only [h₃ rfl]

theorem paired_small {a : ℤ} {θ : ℝ} (hp : 0 < P) (hq : 0 < Q) (hd : 0 < D)
    (ha : |(a:ℝ)| ≤ A) (hA : 1 ≤ A) (h : 12*D*A < Q)
    (he : |θ| ≤ 1/(2*(P*Q))) : 6*D*P*(|(a:ℝ)|/(P*Q)+|θ|) < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right ha (by positivity)) he) (by positivity : 0 ≤ 6*D*P))
  have h₀ := mul_le_mul_of_nonneg_left hA hd.le
  field_simp
  linarith

end Niceness.Audit.Many
