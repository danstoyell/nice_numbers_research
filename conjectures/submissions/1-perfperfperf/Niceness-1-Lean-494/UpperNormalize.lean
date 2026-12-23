import MiddleRate

noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset Real

theorem normalize {b : ℕ} (hf : b ∈ powTwoFamily) (hb : 1000 ≤ b) (B : ℝ) :
    (b:ℝ)*(1002*exp (-(B+10)*b)*(b:ℝ)^rootLen b) ≤ exp (-B*b)*(A b).card := by
  have bp : 0 < b := by omega
  have hA : (b:ℝ)^rootLen b ≤ (b:ℝ)^2*(A b).card := by
    have h : b^rootLen b ≤ b^2*(A b).card := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Low.full_sieve hf (by omega)))
      rw [← pow_add, Nat.add_sub_of_le (by unfold rootLen; omega)]
    exact_mod_cast h
  have e : (b:ℝ)^3*1002*exp (-(B+10)*b) ≤ exp (-B*b) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_exp,log_exp]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<b by positivity),
      log_le_sub_one_of_pos (show (0:ℝ)<1002 by norm_num),
      show (1000:ℝ) ≤ b by exact_mod_cast hb]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA
    (by positivity)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

end Niceness.Audit.UpperLayout
