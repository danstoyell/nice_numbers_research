import ManyCubic

/-! # Simultaneous control of the two nonlinear coefficients -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight Niceness.C3
set_option maxRecDepth 4000

variable {K a c d u : ℝ} {N : ℕ}

theorem cubic_nonlin (hk : 100 ≤ K) (hn : K^200 ≤ N)
    (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, turnZ (poly a c d u n)‖) :
    ∃ p : ℕ, 0 < p ∧ (p:ℝ) ≤ K^122 ∧ NearInteger (p*c) (K^257/N^2) ∧
      NearInteger (p*a) (K^257/N^3) := by
  have kp : 0 < K := by linarith
  have np : 0 < (N:ℝ) := (pow_pos kp _).trans_le hn
  have np' : 1 ≤ (N:ℝ) := by linarith only [bigpower hk (by decide : 1≤200),hn]
  obtain ⟨M,z,q,hM,hm,hq,hq',S,hs,hc,ht⟩ := many_detections hk hn h
  obtain ⟨s,hp,hp',h₂⟩ := tighten hk np hn hM hm hs hc (fun i hi => (ht i hi).2.2.1)
  obtain ⟨t,ht,ht',h₃⟩ := tighten hk np (hn.trans (le_self_pow₀ np' (by decide : 2 ≠ 0)))
    hM hm hs hc (fun i hi => (ht i hi).2.2.2)
  have cost {m : ℕ} {x L : ℝ} (hm : (m:ℝ) ≤ K^51) (hL : 0 < L)
      (h : NearInteger x (K^206/L)) : NearInteger (m*x) (K^257/L) := by
    apply near_le (near_scale m h)
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    apply (mul_le_mul_of_nonneg_right hm (pow_pos kp _).le).trans_eq
    rw [←pow_add]
  refine ⟨6*s*t*q,by positivity,?_,?_,?_⟩
  · push_cast
    rw [mul_assoc (6:ℝ),mul_assoc (6:ℝ)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hp' ht' (by positivity) (by positivity)) hq'
        (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 6)).trans
    rw [←pow_add,←pow_add]
    exact absorb hk (by norm_num) (by decide)
  · have hc : ((3*t:ℕ):ℝ) ≤ K^51 := by
      push_cast
      exact (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 3)).trans
        (absorb hk (by norm_num) (by decide))
    rw [sq]
    convert cost hc (by positivity) h₂ using 1
    push_cast
    ring
  · have hc : ((2*s:ℕ):ℝ) ≤ K^51 := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ) ≤ 2)).trans
        (absorb hk (by norm_num) (by decide))
    rw [pow_succ (N:ℝ) 2]
    convert cost hc (by positivity) h₃ using 1
    push_cast
    ring

end Niceness.Audit.Many
