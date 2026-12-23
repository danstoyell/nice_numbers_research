import PairedSlopeScale

/-! Leading-coefficient tests and the horizontal cube obstruction. -/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 16000

variable {P Q U V q j : ℕ} {X : ℝ} {a r w : ℤ}

def Apart (X : ℝ) (Q : ℕ) (w : ℤ) :=
  ∃ v : ℤ, X^610 ≤ |(v:ℝ)| ∧ |(v:ℝ)| ≤ X^722 ∧ (Q:ℤ) ∣ w-v

structure Mode (X : ℝ) (a r : ℤ) : Prop where
  an : a ≠ 0
  au : |(a:ℝ)| ≤ X^10
  ru : |(r:ℝ)| ≤ X^10

theorem Scale.lone (h : Scale X P Q U) (m : Mode X a r)
    (qp : 0<q) (qu : (q:ℝ) ≤ X^163) (jp : 0<j) (ju : j≤6) :
    ¬ (P:ℤ) ∣ q*(j*(a*U)) := by
  rw [← mul_assoc,← mul_assoc]
  exact h.no_tiny (mul_ne_zero (by positivity) m.an)
    ((scaled h.xb qu m.au ju).trans (grow h.xb (by decide)))

theorem Scale.joint (h : Scale X P Q U) (m : Mode X a r)
    (vp : 0<V) (pv : V∣P ∨ P∣V) (qp : 0<q) (qu : (q:ℝ) ≤ X^163) (jp : 0<j) (ju : j≤6)
    (div : (P:ℤ) ∣ q*(j*(a*U+r*V))) : a*U+r*V=0 := by
  have e := h.cancel vp pv (mul_ne_zero (by positivity) m.an)
    (scaled h.xb qu m.au ju) (scaled h.xb qu m.ru ju) (by
      convert div using 1
      ring)
  rw [mul_assoc,mul_assoc (q*j:ℤ) r,← mul_add] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem Scale.cross (h : Scale X P Q U) (m : Mode X a r) (wsep : Apart X Q w)
    (qp : 0<q) (qu : (q:ℝ) ≤ X^163) (eq : a*U+r*V=0) :
    ¬ (P:ℤ) ∣ q*(6*(r*V)*w) := by
  intro d
  obtain ⟨v,vl,vu,k,hk⟩ := wsep
  have vn : v≠0 := by
    intro e; rw [e,Int.cast_zero,abs_zero] at vl
    exact (pow_pos h.xp _).not_ge vl
  have z : |(((q*(6:ℕ)*a)*v:ℤ):ℝ)| ≤ X^897 := by
    rw [Int.cast_mul,abs_mul]
    exact (mul_le_mul (scaled h.xb qu m.au (le_refl (6:ℕ))) vu (abs_nonneg _)
      (pow_pos h.xp _).le).trans (by rw [← pow_add];exact grow h.xb (by decide))
  apply h.no_tiny (mul_ne_zero (mul_ne_zero (by positivity) m.an) vn) z
  obtain ⟨t,ht⟩ := d
  refine ⟨-t-6*q*a*k,?_⟩
  rw [h.product,Nat.cast_mul] at ht ⊢
  have e := eq_neg_of_add_eq_zero_right eq
  rw [e] at ht
  push_cast
  linear_combination -ht - 6*(q:ℤ)*a*U*hk

end Niceness.Audit.PairedSlope
