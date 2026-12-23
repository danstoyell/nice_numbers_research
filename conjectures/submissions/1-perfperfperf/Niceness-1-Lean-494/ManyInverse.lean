import ManyFreeze

/-! # Detection of the linear term of an arbitrary large cubic sum -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight Niceness.C3
set_option maxRecDepth 4000
variable {K a c d u : ℝ} {N : ℕ}

theorem cubic_inverse (hk : 100 ≤ K) (hn : K^302 ≤ N)
    (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, turnZ (poly a c d u n)‖) :
    Detected (K^302) (1/(N:ℝ)) d := by
  have kp : 0 < K := by linarith
  have np : 0 < (N:ℝ) := (pow_pos kp _).trans_le hn
  obtain ⟨q,hq,hu,hc,ha⟩ := cubic_nonlin hk ((grow hk (by decide)).trans hn) h
  obtain ⟨M,hM,hm,hl⟩ := window (show 0 < K^300 by positivity)
    ((absorb hk (by norm_num : (2:ℝ) ≤ 100) (by decide : 300<302)).trans hn)
  have hwin : 4*K*q*M ≤ N := by
    apply le_trans _ hm
    rw [mul_comm (M:ℝ)]
    apply mul_le_mul_of_nonneg_right _ hM.le
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*K)).trans
    rw [mul_assoc,←pow_succ']
    exact absorb hk (by norm_num) (by decide)
  have es := shift_plain (P := poly a c d u) kp hwin h
  have el := extract_linear (f := fun n => turnZ (poly a c d u n))
    (g := fun j => turnZ (q*d*j)) kp np (by simp [turn_norm])
    (by simpa using es) (cubic_freeze hk np hm hu hc ha)
  have he := linear_inverse (c := 0) (x := q*d) (K := 4*K) (by positivity) hM (by simpa using el)
  refine ⟨q,hq,hu.trans (grow hk (by decide)),near_le he ?_⟩
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ hM np]
  linarith only [mul_le_mul_of_nonneg_left hl kp.le,mul_le_mul_of_nonneg_right
    (absorb hk (by norm_num : (80:ℝ)≤100) (by decide : 301 < 302)) hM.le]

end Niceness.Audit.Many
