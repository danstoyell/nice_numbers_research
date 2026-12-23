import UpperCompare
import UpperActual

/-! # Boundary estimates for the target cube block -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {R P W c p S Q D K i j z : ℕ} {τ : ℝ}

structure Target (R P Q K D : ℕ) : Prop where
  kp : 0 < K
  size : K ≤ R
  split : Q = K * D
  low : P^2 ≤ Q
  place : cubeRange R P D

theorem target_of_retained {m d : ℤ} (h : UpperSlope.Retained R P Q m d)
    (kp : 0 < K) (kr : K ≤ R) (hd : Q = K * D) :
    Target R P Q K D := by
  have rp : 0 < R := by linarith [h.large]
  have h1 := Nat.le_of_dvd h.qp h.low
  have lo : P^2 ≤ Q := (Nat.le_mul_of_pos_right _ (pow_pos rp _)).trans h1
  refine ⟨kp,kr,hd,lo,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ kp
    rw [← hd, mul_comm]
    apply le_trans _ h1
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (kr.trans (Nat.le_self_pow (by decide) _))
  · apply le_trans _ (h.high.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right rp (by decide : 42≤240))))
    rw [hd]
    exact Nat.le_mul_of_pos_left _ kp

def root (P p y i : ℕ) := UpperSlope.lift P (loc p y) i

namespace Fit

theorem original_rim (h : Fit R P W c p S τ) (ht : Target R P Q K D)
    (i z : ℕ) (v : ℤ) :
    Rim R P W c p (fun y => original K Q (root P p y i) v z) := by
  let a := (p:ℝ) + P*(i:ℝ) + v + z
  have he (y : ℕ) : original K Q (root P p y i) v z = ((y:ℝ)+a)^3/D := by
    unfold original phase root UpperSlope.lift loc a
    rw [ht.split]
    push_cast
    rw [mul_comm (K:ℝ) (D:ℝ), ← div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ht.kp.ne')]
    ring
  simp_rw [he]
  exact h.toCell.cubic ht.place _ _

theorem target_near (h : Fit R P W c p S τ) (ht : Target R P Q K D)
    (hi : i ∈ range (R^20)) (hz : z ∈ range R) {v : ℤ}
    (hv : |(v:ℝ)| ≤ reach R) {f : ZMod K → ℂ} (hf : boundedAE f) :
    Near W (weight R P c p) τ 1
      (fun y => f (index K (original K Q (root P p y i) v z)))
      (fun y => f (index K (line K Q (root P p y i) v z))) := by
  apply h.estimate (h.original_rim ht i z v) (fun _ => hf _) (fun _ => hf _)
  intro y hy he
  have h1 := h.toCell.lift (show p+y<P by have := h.inside;omega) (mem_range.mp hi)
  have hz' : |((z:ℤ):ℝ)| ≤ R := by simpa using (Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hz).le)
  have he' := (h.toCell.far_error ht.size ht.low).trans h.tl
  exact congrArg f (index_stable (taylor_index (Nat.cast_nonneg R) h.toCell.short
    h.toCell.reach_le h1 hv hz' he') he).symm

theorem pair_near (h : Fit R P W c p S τ) (ht : Target R P Q K D)
    (hi : i ∈ range (R^20)) (hz : z ∈ range R) {f : ZMod K → ℂ} (hf : boundedAE f) :
    Near W (weight R P c p) τ 2
      (fun y => actualPair Q f (root P p y i) (step R c) z)
      (fun y => pair Q f (root P p y i) (step R c) z) :=
  Near.mul (fun _ => weight_pos _ _ _ _ _)
    (h.target_near ht hi hz (v:=0) (by simp [reach]) hf)
    (h.target_near ht hi hz h.rise hf).conjugate
end Fit
end Niceness.Audit.Upper
