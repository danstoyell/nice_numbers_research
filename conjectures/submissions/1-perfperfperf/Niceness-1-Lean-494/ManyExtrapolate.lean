import ManyLeading

/-! # Simultaneous extrapolation for a real quadratic, including its value at zero -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight

variable {L : ℕ} {K a c d ε : ℝ} {S : Finset ℕ}

theorem near_scale_le {E U x u : ℝ} {m : ℕ} (h : NearInteger x (E/U))
    (hp : 0 ≤ E) (hu : 0 < U) (hm : (m:ℝ) ≤ u*U) :
    NearInteger (m*x) (u*E) := by
  apply near_le (near_scale m h)
  rw [←mul_div_assoc,div_le_iff₀ hu,mul_right_comm u]
  exact mul_le_mul_of_nonneg_right hm hp

theorem extrapolate (hk : 100 ≤ K) (hl : K^60 ≤ L)
    (he : 0 ≤ ε) (he' : K^60*ε ≤ 1)
    (hs : S ⊆ range L) (hc : (L:ℝ) ≤ K*S.card)
    (hh : ∀ i ∈ S, NearInteger (quadratic a c d i) ε) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^60 ∧ NearInteger (q*d) (K^60*ε) ∧
      NearInteger (q*c) (K^60*ε/L) ∧ NearInteger (q*a) (K^60*ε/L^2) := by
  have kp : 0 < K := by linarith
  have lp : 0 < (L:ℝ) := by linarith only [hl,bigpower hk (by decide : 1 ≤ 60)]
  obtain ⟨q,hq,hu,ha⟩ := hits_leading hk hl he he' hs hc hh
  have hsum {u v x : ℝ} {m n : ℕ} (hu : u ≤ K^m) (hv : v ≤ K^m) (e : m<n)
      (h : NearInteger x (u*ε+v*ε)) : NearInteger x (K^n*ε) := by
    apply near_le h
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right ((show u+v ≤ 2*K^m by linarith).trans
      (absorb hk (by norm_num) e)) he
  have h₂ (i : ℕ) (hi : i ∈ S) : NearInteger (q*c*i+q*d) (K^54*ε) := by
    have h₁ : ((i^2:ℕ):ℝ) ≤ 1*(L:ℝ)^2 := by
      rw [one_mul,Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (mem_range.mp (hs hi)).le) _
    have hh' := near_scale_le ha (by positivity) (by positivity) h₁
    rw [one_mul] at hh'
    have h := near_sub (near_scale q (hh i hi)) hh'
    rw [show (q:ℝ)*quadratic a c d i-((i^2:ℕ):ℝ)*(q*a) = q*c*i+q*d by
      unfold quadratic; push_cast; ring] at h
    exact hsum (hu.trans (grow hk (by decide : 27 ≤ 53))) le_rfl (by decide) h
  have err : K^4*(K^54*ε) ≤ 1 := by
    rw [←mul_assoc,←pow_add]
    exact (mul_le_mul_of_nonneg_right (grow hk (by decide : 4+54 ≤ 60)) he).trans he'
  obtain ⟨t,ht,ht',h₃⟩ := recurrence hk ((grow hk (by decide)).trans hl) (by positivity) err hs hc h₂
  rw [←mul_assoc (K^4),←pow_add] at h₃
  have h4 : (t:ℝ)*(K^54*ε) ≤ K^58*ε := by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he
    apply (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ K^54)).trans
    rw [←pow_add]
    exact grow hk (by decide)
  refine ⟨t*q,by positivity,?_,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul ht' hu (by positivity) (by positivity)).trans
    rw [←pow_add]
    exact grow hk (by decide)
  · obtain ⟨i,hi⟩ : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at hc
      exact lp.not_ge hc
    have h₅ : (i:ℝ) ≤ 1*L := by rw [one_mul]; exact Nat.cast_le.mpr (mem_range.mp (hs hi)).le
    have h := near_scale_le h₃ (by positivity) lp h₅
    rw [one_mul] at h
    have e := near_sub (near_le (near_scale t (h₂ i hi)) h4) h
    rw [show (t:ℝ)*(q*c*i+q*d)-i*(t*(q*c)) = ((t*q:ℕ):ℝ)*d by push_cast; ring] at e
    exact hsum le_rfl le_rfl (by decide) e
  · rw [Nat.cast_mul,mul_assoc]
    exact near_le h₃ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (grow hk (by decide)) he) lp.le)
  · rw [Nat.cast_mul,mul_assoc]
    apply near_le (near_scale t ha)
    rw [←mul_div_assoc,←mul_assoc (t:ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ he
    apply (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ K^53)).trans
    rw [←pow_add]
    exact grow hk (by decide)

end Niceness.Audit.Many
