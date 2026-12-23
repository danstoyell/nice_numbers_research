import PairedSlopeDetect
import UpperSlopePowers

/-!
# Dyadic cancellation for the paired slopes

Use U=P/Q for the target slope and V=P²/(exclusive top) for
the nuisance. Both multipliers are integers even below place P.
-/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 16000

structure Scale (X : ℝ) (P Q U : ℕ) : Prop where
  large : 1000 ≤ X
  product : P=Q*U
  up : 0<U
  lower : X^898 ≤ Q

variable {P Q U V q : ℕ} {X : ℝ} {a r : ℤ}

theorem Scale.xb (h : Scale X P Q U) : 100 ≤ X := by linarith [h.large]
theorem Scale.xp (h : Scale X P Q U) : 0 < X := by linarith [h.large]
theorem Scale.qp (h : Scale X P Q U) : 0 < Q := Nat.cast_pos.mp ((pow_pos h.xp _).trans_le h.lower)
theorem Scale.pp (h : Scale X P Q U) : 0 < P := h.product.symm ▸ Nat.mul_pos h.qp h.up
theorem Scale.length (h : Scale X P Q U) : X^500 ≤ P := by
  rw [h.product]
  exact ((grow h.xb (by decide : 500≤898)).trans h.lower).trans
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ h.up))

theorem Scale.no_tiny (h : Scale X P Q U) (an : a≠0) (ha : |(a:ℝ)| ≤ X^897) :
    ¬ (P:ℤ) ∣ a*U := by
  intro dvd
  have up := h.up
  rw [h.product,Nat.cast_mul] at dvd
  have d : (Q:ℤ) ∣ a := (mul_dvd_mul_iff_right (by positivity : (U:ℤ)≠0)).mp dvd
  have u : (Q:ℝ) ≤ |(a:ℝ)| := by
    have l := Int.le_of_dvd (abs_pos.mpr an) (show (Q:ℤ) ∣ |a| by
      rcases le_total 0 a with z|z
      · rwa [abs_of_nonneg z]
      rwa [abs_of_nonpos z,dvd_neg])
    exact_mod_cast l
  have : 1<X := by linarith [h.large]
  exact (pow_lt_pow_right₀ this (by decide : 897 < 898)).not_ge ((h.lower.trans u).trans ha)

theorem Scale.cancel (h : Scale X P Q U) (vp : 0<V) (pv : V∣P ∨ P∣V)
    (an : a≠0) (ha : |(a:ℝ)| ≤ X^174) (hr : |(r:ℝ)| ≤ X^174)
    (div : (P:ℤ) ∣ a*U+r*V) : a*U+r*V=0 := by
  have xp := h.xp
  have qp := h.qp
  have pp := h.pp
  have up := h.up
  obtain ⟨p,eq⟩ := div
  have v : r*(V:ℝ)/P - p = -(a/(Q:ℝ)) := by
    have z : a*(U:ℝ)+r*(V:ℝ) = P*(p:ℝ) := by exact_mod_cast eq
    rw [h.product,Nat.cast_mul] at z ⊢
    field_simp
    linarith only [z]
  have nz : r*(V:ℝ)/P-p ≠ 0 := by
    rw [v]
    exact neg_ne_zero.mpr (div_ne_zero (by exact_mod_cast an) (by positivity))
  have u : (1+|(r:ℝ)|)*|r*(V:ℝ)/P-p| < 1 := by
    rw [v,abs_neg,abs_div,Nat.abs_cast,← mul_div_assoc,div_lt_one (by positivity)]
    apply lt_of_lt_of_le _ h.lower
    apply lt_of_le_of_lt (mul_le_mul (add_le_add le_rfl hr) ha (abs_nonneg _) (by positivity : 0≤1+X^174))
    linarith only [grow h.xb (by decide : 174 ≤ 348),absorb h.xb
      (by norm_num : (4:ℝ) ≤ 100) (by decide : 348<898),pow_pos xp 348]
  have e : p=0 := by exact_mod_cast no_wrap pv vp pp nz u
  rwa [e,mul_zero] at eq

theorem scaled (hx : 100 ≤ X) (qu : (q:ℝ) ≤ X^163)
    (ha : |(a:ℝ)| ≤ X^10) {j : ℕ} (ju : j ≤ 6) :
    |((q*j*a:ℤ):ℝ)| ≤ X^174 := by
  have xp : 0<X := by linarith
  have j6 : (j:ℝ) ≤ 6 := by exact_mod_cast ju
  push_cast
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(q:ℝ)*j)]
  apply (mul_le_mul (mul_le_mul qu j6 (by positivity) (by positivity))
    ha (by positivity) (by positivity)).trans
  linarith only [absorb hx (by norm_num : (6:ℝ)≤100) (by decide : 173<174)]

end Niceness.Audit.PairedSlope
