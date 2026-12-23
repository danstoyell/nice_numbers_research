import BucketToll

noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper UpperSlope
open scoped Classical ComplexConjugate
variable {R P W T : ℕ} {u : ℕ → ℕ} {G : ℕ → ℂ} {y : ℝ}

theorem triangle (sel : Selection R W P u) (rl : 1000 ≤ R)
    (room : R^20000 ≤ W) (base : P=W*R^210) (tp : 0 < T)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hy : 1/(R:ℝ) ≤ y^4)
    (good : Plenty R W P T u G y) (ξ : ℝ) :
    (∑ a ∈ range (R^210), ∑ d ∈ range (R^25),
       ((R^25-d:ℕ):ℝ) * toll R W P T u ξ G a d)
        ≤ ((R^25:ℕ):ℝ)^2*P*T*(32/R + 128*(3*y^2 + 1028/R)) := by
  have rp : 0 < R := by omega
  rw [sum_comm,← add_sum_erase _ _ (mem_range.mpr (pow_pos rp 25)),mul_add]
  apply add_le_add _ (off_diagonal sel rl room base tp hg hy good ξ)
  apply (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
    (zero (R:=R) (W:=W) (P:=P) (T:=T) hg u ξ a 0)
      (Nat.cast_nonneg (R^25-0)))).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,base,Nat.sub_zero]
  unfold modes
  push_cast
  field_simp

end Niceness.Audit.Bucket
