import ManyModes
import ManyPerturb

/-! # Sparse cubic coefficients in the paired square and cube windows -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl Progression AuxNiceness.C3.Cost.Mid

variable {I : Type} [Fintype I] {K F U J : ℝ} {n P Q R j : ℕ} {a : ℤ}
    {u C : I → ℝ} {ps : ℕ → List LawAE} {S : Finset ℕ}

/-- Estimate with all displacements held fixed throughout the x average.
The tests may use different progression lengths and steps at each x. -/
theorem paired_mode (hk : 100 ≤ K) (hR : K^(charge n) ≤ R) (hP : R ≤ P)
    (hs : S ⊆ range P) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (ha : a ≠ 0) (ha' : |(a:ℝ)| ≤ J) (hj : j = 2 ∨ j = 3)
    (hJ : 1 ≤ J) (hsmall : 12*K^(charge n)*J < Q) (hscale : 2*K^(charge n)*Q < R*(P:ℝ))
    (hu : 0 ≤ U) (hu' : ∀ i, |u i| ≤ U) (hc : ∑ i, |C i| ≤ F/(P:ℝ)^2)
    (h₂ : j = 2 → 6*F*U*Q ≤ P) (h₃ : j = 3 → 2*F*Q ≤ P)
    (w : ∀ x, I → Path (ps x).length) :
    (∑ x ∈ S, integrated R ((a:ℝ)*(j*(x:ℝ)^(j-1)/Q)) P (fun i => (x:ℝ)+u i) 0 C (ps x) (w x)) ≤
      (P:ℝ)/K := by
  have kp : 0 < K := by linarith
  have rp : 0 < (R:ℝ) := (pow_pos kp _).trans_le hR
  have pp : 0 < (P:ℝ) := rp.trans_le (Nat.cast_le.mpr hP)
  have jp : 0 < J := by linarith
  have qp : 0 < (Q:ℝ) := lt_trans (by positivity) hsmall
  have gap := paired_gap hj pp qp hu hu' hc h₂ h₃
  have scale : 2*(K^(charge n)/R)*(P*(Q:ℝ)) < P*(P:ℝ)^(j-1) := by
    have ge : (P:ℝ) ≤ (P:ℝ)^(j-1) :=
      le_self_pow₀ (by exact_mod_cast Nat.cast_pos.mp pp : (1:ℝ) ≤ P) (by omega)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ge pp.le)
    field_simp
    nlinarith only [hscale]
  have eq (x : ℕ) : (a:ℝ)*(j*(x:ℝ)^(j-1)/Q) = angle j P (P*(Q:ℝ)) a x := by
    unfold angle
    field_simp
  simp_rw [eq]
  exact mode_bound hk (hR.trans (Nat.cast_le.mpr hP)) hR hs hl hp ha hj pp (by positivity)
    scale (paired_small pp qp (by positivity) ha' hJ hsmall gap) (.inl gap) w

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.paired_mode
