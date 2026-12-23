import TierMass
noncomputable section
namespace Niceness.SparseWork
open Finset Real
variable {b X Y Q U V : ℕ}

def depth : ℕ := 1000000

theorem tier_price (hb : 2 ≤ b) (hq : exp (100000000*b) ≤ (X:ℝ))
    (hy : 0 < Y) (hsize : Y ≤ X*b) :
    5 * (billAL b depth Y)^2 ≤ exp (-108*b) * (X:ℝ)^(1/10000:ℝ) := by
  have hp : (0:ℝ) < X := (exp_pos _).trans_le hq
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hx : 100000000*b ≤ log (X:ℝ) := by
    simpa only [log_exp] using log_le_log (exp_pos _) hq
  have hy' : log (Y:ℝ) ≤ log X + log b := by
    rw [← log_mul hp.ne' (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast hsize)
  apply (log_le_log_iff (by unfold billAL; positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by unfold billAL; positivity),log_pow,billAL,
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hp]
  norm_num [depth]
  linarith [log_le_self (Nat.cast_nonneg b),log_le_self (by norm_num : (0:ℝ) ≤ 5)]

theorem loss_tiny (hq : 2 ≤ Q) (hu : Q^40 ≤ U) (hv : Q^40 ≤ V) :
    loss Q U V ≤ 1/(Q:ℝ)^28 := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hq
  have hp : (0:ℝ) < Q := by linarith
  have h1 : (Q:ℝ)^40 ≤ U := by exact_mod_cast hu
  have h2 : (Q:ℝ)^40 ≤ V := by exact_mod_cast hv
  unfold loss
  calc
    _ ≤ (2*(Q:ℝ))^2 * (16*(Q/(Q:ℝ)^40)+(Q:ℝ)^2/(Q:ℝ)^40) := by
      gcongr; linarith
    _ ≤ _ := by
      field_simp
      have hpow : (2:ℝ)^8 ≤ (Q:ℝ)^8 := pow_le_pow_left₀ (by norm_num) h _
      nlinarith [mul_le_mul_of_nonneg_right hpow hp.le]

theorem tier_bottom (hb : 2 ≤ b) (hq : exp (100000000*b) ≤ (Q:ℝ))
    {u v : ℝ} (hu : u ≤ 1/(Q:ℝ)^28) (hv : v ≤ 1/(Q:ℝ)^28) :
    (b:ℝ)^6*(Q:ℝ)^3*billAL b depth Q*(u+2*v) ≤ exp (-108*b) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hle : (b:ℝ) ≤ Q := by linarith [add_one_le_exp (100000000*b)]
  have hp : (0:ℝ) < Q := by linarith
  have h1 : 1 ≤ (Q:ℝ) := by linarith
  have hc : billAL b depth Q ≤ (Q:ℝ)^12 := by
    rw [billAL,show 12=8+(4:ℕ) by decide,pow_add]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hle _) _ (exp_pos _).le (by positivity)
    rw [← exp_log (pow_pos hp 4),log_pow,exp_le_exp]
    norm_num [depth]; linarith [log_nonneg h1]
  have he : 1/(Q:ℝ) ≤ exp (-108*b) := by
    rw [neg_mul,exp_neg,one_div]
    have hg : exp (108*(b:ℝ)) ≤ Q := (exp_le_exp.mpr (by linarith : 108*(b:ℝ) ≤ 100000000*b)).trans hq
    simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) hg
  calc
    _ ≤ (b:ℝ)^6*(Q:ℝ)^3*billAL b depth Q*(3/(Q:ℝ)^28) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold billAL; positivity)
      rw [div_eq_mul_inv] at hu hv ⊢
      linarith
    _ ≤ (Q:ℝ)^6*(Q:ℝ)^3*(Q:ℝ)^12*(3/(Q:ℝ)^28) := by gcongr; unfold billAL; positivity
    _ ≤ 1/(Q:ℝ) := by
      field_simp
      exact le_trans (by norm_num : (3:ℝ) ≤ 2^6) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    _ ≤ _ := he

end Niceness.SparseWork
