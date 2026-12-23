import PairedSlopeCancel

/-! Horizontal separation for a square target even when the slope cancels. -/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 16000

variable {P Q U : ℕ} {X : ℝ} {a r w : ℤ}

theorem Scale.square (h : Scale X P Q U) (m : Mode X a r)
    (qu : (Q:ℝ) ≤ X^904) (wsep : Apart X Q w) :
    ¬ NearInteger (-(2*(a:ℝ)*w)/Q) (2/X^300) := by
  have xp := h.xp
  have qp := h.qp
  obtain ⟨v,vl,vu,k,hk⟩ := wsep
  rintro ⟨p,hp⟩
  let z : ℤ := p+2*a*k
  have e : |2*(a:ℝ)*v+(z:ℝ)*Q| ≤ 2*X^604 := by
    have s : (w:ℝ)-v = Q*k := by exact_mod_cast hk
    rw [show 2*(a:ℝ)*v+(z:ℝ)*Q = -((-(2*(a:ℝ)*w)/Q-p)*Q) by
      unfold z;push_cast;field_simp;linear_combination -2*(a:ℝ)*s,abs_neg,abs_mul,Nat.abs_cast]
    exact (mul_le_mul hp qu (by positivity) (by positivity)).trans_eq (by field_simp)
  have t : 2*X^610 ≤ |2*(a:ℝ)*v| ∧ |2*(a:ℝ)*v| ≤ 2*X^732 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    refine ⟨mul_le_mul_of_nonneg_left (vl.trans (le_mul_of_one_le_left (abs_nonneg _)
      (integer_bound (z:=a) (by exact_mod_cast m.an)))) (by norm_num),?_⟩
    rw [show (732:ℕ)=10+722 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul m.au vu (abs_nonneg _) (by positivity)) (by norm_num)
  have zz : (z:ℝ)=0 := by
    apply tiny_integer
    have v' := abs_sub (2*(a:ℝ)*v+(z:ℝ)*Q) (2*(a:ℝ)*v)
    rw [add_sub_cancel_left,abs_mul,Nat.abs_cast] at v'
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) Q)
    linarith only [h.lower,t.2,e,v',grow h.xb (by decide : 604≤732),
      absorb h.xb (by norm_num : (8:ℝ)≤100) (by decide : 732<898),pow_pos xp 732]
  rw [zz,zero_mul,add_zero] at e
  linarith only [e,t.1,absorb h.xb (by norm_num : (2:ℝ)≤100) (by decide : 604<610),pow_pos xp 604]

end Niceness.Audit.PairedSlope
