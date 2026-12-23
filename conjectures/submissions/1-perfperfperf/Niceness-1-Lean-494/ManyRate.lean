import ManyExceptional

/-! # Choosing the exceptional width for any fixed exponential rate -/
noncomputable section
namespace Niceness.Audit.Many
open Real

variable {b m j H N r K : ℕ} {X κ B : ℝ}

theorem cancel_moment {L : ℝ} (hH : 0 < H) (hX : (H:ℝ)^K ≤ X)
    (h : L * (((H:ℝ)/2)^K)^2 ≤
      2^m * ((H:ℝ)^K*N + ((H:ℝ)^K)^2*(N/X))) :
    L ≤ 2^(m+1) * (4/(H:ℝ))^K * N := by
  have hx := lt_of_lt_of_le (by positivity : (0:ℝ) < H^K) hX
  have h₁ : ((H:ℝ)^K)^2*(N/X) ≤ (H:ℝ)^K*N := by
    rw [←mul_div_assoc,div_le_iff₀ hx,sq]
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hX
      (by positivity : (0:ℝ) ≤ H^K*N))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (((H:ℝ)/2)^K)^2)
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (by positivity : (0:ℝ) ≤ 2^m)).trans_eq
  have he : (4/(H:ℝ))^K * (((H:ℝ)/2)^K)^2 = (H:ℝ)^K := by
    rw [←pow_mul,mul_comm K,pow_mul,←mul_pow,show 4/(H:ℝ)*((H:ℝ)/2)^2=H by field_simp; ring]
  rw [pow_succ,mul_right_comm _ (N:ℝ),mul_assoc ((2:ℝ)^m*2),he]
  ring

theorem rate_bound (hk : 0 < κ) (hB : 0 < B)
    (hH : 4*exp ((B+4)/κ) ≤ H) (hK : κ*b ≤ K) (hm : m+1 ≤ 4*b) :
    (2:ℝ)^(m+1) * (4/(H:ℝ))^K ≤ exp (-B*b) := by
  have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 4*exp ((B+4)/κ)) hH
  have h₁ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₂ : 4/(H:ℝ) ≤ exp (-((B+4)/κ)) := by
    rw [exp_neg,div_le_iff₀ hp,←div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
    exact hH
  apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ (m+1))
    (pow_le_pow_left₀ (by positivity) h₂ K) (by positivity) (by positivity)).trans
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]
  have hm' : ((m+1:ℕ):ℝ) ≤ 4*b := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_right hK (show 0 ≤ (B+4)/κ by positivity)
  rw [show κ*b*((B+4)/κ) = (B+4)*b by field_simp] at h
  linarith

end Niceness.Audit.Many
