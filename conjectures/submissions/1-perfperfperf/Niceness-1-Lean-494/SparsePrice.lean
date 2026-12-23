import SparseSeries
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Real

theorem binomial_small {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (h : k*x ≤ 1/2) :
    (1+x)^k - 1 ≤ 2 * (k*x) := by
  have a := pow_le_pow_left₀ (show 0 ≤ 1+x by positivity)
    (show 1+x ≤ exp x by linarith [Real.add_one_le_exp x]) k
  rw [← Real.exp_nat_mul] at a
  have b := Real.exp_bound_div_one_sub_of_interval
    (show 0 ≤ k*x by positivity) (show k*x < 1 by linarith)
  have hh : 1/(1-k*x) ≤ 2*(k*x)+1 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-k*x)]
    nlinarith [show 0 ≤ k*x by positivity]
  linarith

theorem price_bound {b J ℓ : ℕ} {τ : ℝ} (hb : 2 ≤ b) (hj : J ≤ b) (hl : ℓ ≤ b)
    (ht : 0 ≤ τ) (ht1 : τ ≤ 1) (hsize : 24 ≤ τ^2*b) (hpower : τ^J * (b:ℝ)^5 ≤ 1) :
    (↑(b-1:ℕ):ℝ) * price b J ℓ τ ≤ τ^2/2 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have hJ : (J:ℝ) ≤ b := by exact_mod_cast hj
  have hℓ : (ℓ:ℝ) ≤ b := by exact_mod_cast hl
  let X : ℝ := (↑(ℓ+ℓ:ℕ):ℝ) * ((2*b+1)*τ^J)
  have hx : 0 ≤ X := by unfold X; positivity
  have hX : X ≤ 6*(b:ℝ)^2*τ^J := by
    unfold X
    push_cast
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hm : 2*(b:ℝ)^2*X ≤ τ^2/2 := by
    apply le_of_mul_le_mul_right _ hp
    have hg := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2*(b:ℝ)^3 by positivity)
    linarith
  have hhalf : X ≤ 1/2 := by
    have haux : 1 ≤ 2*(b:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right haux hx]
  have hbin := binomial_small (by positivity : (0:ℝ) ≤ (2*b+1)*τ^J) hhalf
  unfold price
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hbin
    (mul_nonneg (by linarith : (0:ℝ) ≤ b-1) (Nat.cast_nonneg J)))
  change ((b:ℝ)-1)*J*(2*X) ≤ _
  apply le_trans _ hm
  have hle : ((b:ℝ)-1)*J ≤ (b:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) J]
  linarith [mul_le_mul_of_nonneg_right hle hx]

end Niceness.Audit.Joint.Perm
