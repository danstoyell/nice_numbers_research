import AuxLinearWords

/-! Uniform bounds for the Fejér kernel on the real line. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid

variable {J : ℕ} {x y : ℝ}

theorem amplitude (J : ℕ) (t : ℝ) : ‖∑ q ∈ range J, turnZ (q*t)‖ ≤ J := by
  apply (norm_sum_le _ _).trans
  simp [turn_norm]

theorem cap (hj : 0 < J) (x : ℝ) : fejAB J x ≤ J := by
  rw [fejAB, div_le_iff₀ (by positivity), ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (amplitude _ _) _

theorem square_move {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : A ≤ J) (hb : B ≤ J) (hj : 0 < J)
    (he : |A-B| ≤ 16*(J:ℝ)^2*t) :
    |A^2/(J:ℝ) - B^2/(J:ℝ)| ≤ 32*(J:ℝ)^2*t := by
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (J:ℝ)),
    div_le_iff₀ (by positivity),sq_sub_sq,abs_mul]
  rw [abs_of_nonneg (show 0 ≤ A+B by positivity)]
  have u := mul_le_mul_of_nonneg_left (show A+B ≤ 2*J by linarith) (abs_nonneg (A-B))
  nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg J)]

theorem lip (hj : 0 < J) (x y : ℝ) (a : ℤ) :
    |fejAB J x-fejAB J y| ≤ 32*(J:ℝ)^2*|x-y-a| :=
  square_move (norm_nonneg _) (norm_nonneg _) (amplitude _ _) (amplitude _ _) hj
    (ray_moveAB J x y a)

end Niceness.Audit.Bucket
