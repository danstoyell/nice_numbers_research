import ManySingle

/-! # All sparse smoothed digits at one nonzero target mode -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle

variable {I : Type} [Fintype I] {K F U A : ℝ} {b n P Q R j J s : ℕ} {a : ℤ}
    {u D : I → ℝ} {ps : ℕ → List LawAE} {S : Finset ℕ}

theorem paired_smoothed (hk : 100 ≤ K) (hR : K^(charge n) ≤ R) (hP : R ≤ P)
    (hs : S ⊆ range P) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (ha : a ≠ 0) (ha' : |(a:ℝ)| ≤ A) (hj : j = 2 ∨ j = 3)
    (hA : 1 ≤ A) (hsmall : 12*K^(charge n)*A < Q) (hscale : 2*K^(charge n)*Q < R*(P:ℝ))
    (hu : 0 ≤ U) (hu' : ∀ i, |u i| ≤ U)
    (h₂ : j = 2 → 6*F*U*Q ≤ P) (h₃ : j = 3 → 2*F*Q ≤ P)
    (hD : ∀ i, (P:ℝ)^2 ≤ D i*b)
    (hF : ((2^n*Fintype.card I:ℕ):ℝ)*((J*b:ℕ):ℝ) ≤ F)
    (jp : 0 < J) (bp : 0 < b) (hJ : J*b ≤ 2^s)
    {f : I → ℕ → ℂ} (hf : ∀ i d, ‖f i d‖ ≤ 1)
    {X : ℕ → I → ℤ → ℝ} (hX : ∀ x ∈ S, ∀ i z,
      X x i z = ((x:ℝ)+u i + (P:ℝ)*(z:ℝ))^3 / D i) :
    (∑ x ∈ S, sparse R (j*(x:ℝ)^(j-1)/Q) a (ps x) (smoothGroup J b f (X x))) ≤
      (b*(1280*((s:ℝ)+1)))^(2^n*Fintype.card I)*(P/K) := by
  have kp : 0 < K := by linarith
  apply averaged jp bp hJ hf X (fun x => j*(x:ℝ)^(j-1)/Q) a S ps hl (by positivity)
  intro k hM
  apply paired_particle hk hR hP hs hl hp ha ha' hj hA hsmall hscale hu hu' h₂ h₃ hD _ hF hX
  intro i
  have h : |k i| ≤ ((J*b:ℕ):ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast hM i
  exact_mod_cast h

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.paired_smoothed
