import NicenessConjectures.Lemmas

/- The principal term in the paper is already much larger than the proposed
   running time, even after losing a factor of two. This fact is unconditional. -/
namespace Niceness.Audit
open Real

noncomputable def mainTerm (b : ℕ) : ℝ :=
  ((A b).card : ℝ) * (((b : ℝ) - 1) * (b.factorial : ℝ) / (b : ℝ)^b)

theorem mainTerm_lower {b : ℕ} (hb : 200 ≤ b) (hlog : 40 ≤ log (b : ℝ))
    (hcard : b^(rootLen b - 2) ≤ (A b).card) :
    (b : ℝ)^((3/4 : ℝ)*rootLen b) ≤ mainTerm b / 2 := by
  have bp : 0 < (b : ℝ) := by positivity
  have br : (200 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : (1 : ℝ) < b := by linarith
  have fa : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have ha : (b : ℝ)^(rootLen b - 2) ≤ (A b).card := by exact_mod_cast hcard
  have hA : (0 : ℝ) < (A b).card := lt_of_lt_of_le (by positivity) ha
  have ht := Real.log_le_log (by positivity) ha
  have hl : 2 ≤ rootLen b := by unfold rootLen; omega
  rw [log_pow, Nat.cast_sub hl, Nat.cast_ofNat] at ht
  have hf := Stirling.le_log_factorial_stirling (show b ≠ 0 by omega)
  have hpi := Real.log_nonneg (show 1 ≤ 2 * π by linarith [Real.pi_gt_three])
  have ha2 : log 2 ≤ log ((b : ℝ)-1) := log_le_log (by norm_num) (by linarith)
  have hlen : (b : ℝ) ≤ 5*(rootLen b : ℝ) + 1 := by
    exact_mod_cast (show b ≤ 5*rootLen b + 1 by unfold rootLen; omega)
  have hs : (b : ℝ) ≤ ((rootLen b : ℝ) / 4 - 2) * log b := by
    have h1 : 0 ≤ (rootLen b : ℝ) / 4 - 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog h1]
  unfold mainTerm
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow bp, log_div (by positivity) (by norm_num),
    log_mul hA.ne' (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) fa.ne', log_pow]
  linarith

end Niceness.Audit
