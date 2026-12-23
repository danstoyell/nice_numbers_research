import PairedLayoutScale
import UpperNormalize

noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real
variable {b u : ℕ} {B : ℝ}

theorem normalize (l : Scale (rootLen b) u) (hf : b ∈ powTwoFamily) (hb : 1000 ≤ b)
    (hu : exp ((B+10)*b) ≤ ((b^u:ℕ):ℝ)) :
    b*(2*(Y b u:ℝ)*((b^(rootLen b-step u+2):ℕ):ℝ) +
      3*P b (rootLen b) u*R b u*exp (-(B+10)*b)) ≤ exp (-B*b)*(A b).card := by
  have bp : 0<b := by omega
  have e : Y b u*b^(rootLen b-step u+2)*b^u ≤ b^rootLen b := by
    have h := l.room
    have q := l.up
    rw [Y,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right bp
    unfold step at *
    omega
  have v : (Y b u:ℝ)*((b^(rootLen b-step u+2):ℕ):ℝ)*exp ((B+10)*b) ≤ (b:ℝ)^rootLen b := by
    apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
    exact_mod_cast e
  have d : (Y b u:ℝ)*((b^(rootLen b-step u+2):ℕ):ℝ) ≤ exp (-(B+10)*b)*(b:ℝ)^rootLen b := by
    rw [neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
    exact v
  have q : (P b (rootLen b) u:ℝ)*R b u = (b:ℝ)^rootLen b := by exact_mod_cast l.total b
  apply le_trans _ (UpperLayout.normalize hf hb B)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_assoc (3:ℝ),q]
  linarith [show 0 ≤ exp (-(B+10)*b)*(b:ℝ)^rootLen b by positivity]

end Niceness.Audit.PairedLayout
