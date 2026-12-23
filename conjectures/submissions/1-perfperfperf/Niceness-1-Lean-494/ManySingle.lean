import ManyParticle

/-! # Average over retained roots of one smoothed sparse Fourier mode -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {I : Type} [Fintype I] {K F U J M : ℝ} {b n P Q R j : ℕ} {a : ℤ}
    {u D : I → ℝ} {ps : ℕ → List LawAE} {S : Finset ℕ}

/-- All coefficients of the sparse terms can be fixed before the x average.
The progression laws may still depend arbitrarily on x. -/
theorem paired_particle (hk : 100 ≤ K) (hR : K^(charge n) ≤ R) (hP : R ≤ P)
    (hs : S ⊆ range P) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (ha : a ≠ 0) (ha' : |(a:ℝ)| ≤ J) (hj : j = 2 ∨ j = 3)
    (hJ : 1 ≤ J) (hsmall : 12*K^(charge n)*J < Q) (hscale : 2*K^(charge n)*Q < R*(P:ℝ))
    (hu : 0 ≤ U) (hu' : ∀ i, |u i| ≤ U)
    (h₂ : j = 2 → 6*F*U*Q ≤ P) (h₃ : j = 3 → 2*F*Q ≤ P)
    (hD : ∀ i, (P:ℝ)^2 ≤ D i*b) {k : Path n × I → ℤ} (hM : ∀ i, |(k i:ℝ)| ≤ M)
    (hF : ((2^n*Fintype.card I:ℕ):ℝ)*M ≤ F)
    {X : ℕ → I → ℤ → ℝ} (hX : ∀ x ∈ S, ∀ i z,
      X x i z = ((x:ℝ)+u i + (P:ℝ)*(z:ℝ))^3 / D i) :
    (∑ x ∈ S, pathAvg (ps x) (single b R (j*(x:ℝ)^(j-1)/Q) a (X x) k)) ≤ (P:ℝ)/K := by
  have kp : 0 < K := by linarith
  have pp : 0 < (P:ℝ) := ((pow_pos kp _).trans_le hR).trans_le (Nat.cast_le.mpr hP)
  have h := paired_mode hk hR hP hs hl hp ha ha' hj hJ hsmall hscale
    hu (fun i : Path n × I => hu' i.2) (particle_mass pp hD hM hF)
    h₂ h₃ (fun x i => indexPath n (ps x) i.1)
  apply le_trans _ h
  apply sum_le_sum
  intro x hx
  exact (particle_eq (hl x hx) (hX x hx) _ _ _ _ k).le

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.paired_particle
