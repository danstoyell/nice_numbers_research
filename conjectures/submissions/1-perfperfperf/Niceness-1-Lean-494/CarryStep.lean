import CarryJump

/-! # Recovering a phase for the unit derivative from two large rows -/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {s b : ℕ} [NeZero b] {c d : State s} {A : Face s} {f : Fin b → ℂ} {v : State s → ℂ}
  {δ : ℝ} {μ : ℂ}

def Strong (f : Fin b → ℂ) (v : State s → ℂ) (c : State s) (δ : ℝ) :=
  ∃ L : ℂ, ‖L‖ = 1 ∧ 𝔼 w, ‖part f v c w - L‖ ≤ δ

def Step (f : Fin b → ℂ) (μ : ℂ) (δ : ℝ) := 𝔼 i, ‖ratio f i - μ‖ ≤ δ

theorem strong_of_large (hf : UnitMask f) (hv : Cap v) (hc : legal c) (hδ : 0 ≤ δ)
    (h : 1 - ‖op f v c‖ ≤ δ^2/2) : Strong f v c δ :=
  concentrated (part_bound hf hv hc) hδ h

theorem ratio_dist {u v L M t : ℂ} (hL : ‖L‖ = 1) (ht : ‖t‖ = 1) :
    ‖t - M * conj L‖ ≤ ‖u-L‖ + ‖v-M‖ + ‖v-t*u‖ := by
  have he : ‖t - M * conj L‖ = ‖t*L-M‖ := by
    rw [← mul_one ‖t - M * conj L‖, ← hL, ← norm_mul, sub_mul, mul_assoc M,
      mul_comm (conj L), cancel hL, mul_one]
  rw [he]
  have h := norm_sub_le_norm_sub_add_norm_sub (t*L) (t*u) M
  rw [← mul_sub, norm_mul, ht, one_mul, norm_sub_rev L] at h
  have hh := norm_sub_le_norm_sub_add_norm_sub (t*u) v M
  rw [norm_sub_rev (t*u) v] at hh
  linarith

theorem signed_twice (A : Face s) (z : ℂ) : signed A (signed A z) = z := by
  unfold signed
  split <;> simp

theorem step_of_large (hf : UnitMask f) (hv : Cap v) (hs : 0 < s)
    (h0 : Strong f v 0 δ) (h1 : Strong f v (spike s) δ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ Step f μ (2*δ + 2/b) := by
  obtain ⟨L,hL,hL'⟩ := h0
  obtain ⟨M,hM,hM'⟩ := h1
  let A : Face s := univ
  have hi : Inc 0 (spike s) A := ⟨by simp [spike,A],fun B h => by simp [spike,show B ≠ univ from h]⟩
  have hj := jump hf hv legal_zero (legal_spike hs) hi
  refine ⟨signed A (M * conj L),by rw [signed_norm, norm_mul, hM, RCLike.norm_conj, hL, one_mul],?_⟩
  unfold Step
  rw [← digit_uniform 0 A (fun i => ‖ratio f i - signed A (M * conj L)‖)]
  refine le_trans (expect_le_expect (s := univ) (g := fun w =>
    ‖part f v 0 w - L‖ + ‖part f v (spike s) w - M‖ +
    ‖part f v (spike s) w - signed A (ratio f (digit w 0 A))*part f v 0 w‖) ?_) ?_
  · intro w _
    rw [← signed_dist A, signed_twice]
    exact ratio_dist hL (by rw [signed_norm, ratio_norm hf])
  · rw [expect_add_distrib, expect_add_distrib]
    linarith

theorem step_op (hf : UnitMask f) (hv : Cap v) (hc : legal c) (hd : legal d)
    (hi : Inc c d A) (h : Step f μ δ) :
    ‖op f v d - signed A μ * op f v c‖ ≤ 2/b + δ := by
  change ‖(𝔼 w, part f v d w) - signed A μ * (𝔼 w, part f v c w)‖ ≤ _
  rw [mul_expect, ← expect_sub_distrib]
  have hstep : 𝔼 w, ‖ratio f (digit w c A) - μ‖ ≤ δ := by
    rw [digit_uniform c A (fun i => ‖ratio f i - μ‖)]
    exact h
  apply (Circle.norm_average _).trans
  apply le_trans _ (add_le_add (jump hf hv hc hd hi) hstep)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro w _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (signed A (ratio f (digit w c A)) *
    part f v c w) _).trans (add_le_add le_rfl ?_)
  rw [← sub_mul, norm_mul, signed_dist]
  exact mul_le_of_le_one_right (norm_nonneg _) (part_bound hf hv hc w)

end Niceness.Audit.Carry
