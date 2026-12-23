import ManyStripSmooth
import ManyStripEdges
import ParticleTotal

/-! # Integrated nonconstant term on an interior strip, with the actual digits -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {b t n P T N R j Z H s : ℕ} [NeZero b] {τ : ℝ}
    {ps : ℕ → List LawAE} {S : Finset ℕ} {A : Finset (Fin b)}

theorem strip_total (hb : 1000 ≤ b) (ht : 0<t) (ht' : t ≤ b)
    (hu : (b^t)^20 ≤ R) (hr : ((b^t)^32)^charge n ≤ R) (hrn : R ≤ N)
    (hp : R^100 ≤ P) (hT : P*R^100 ≤ T) (hw : T*R^100 ≤ P*N^(j-1))
    (hj : j = 2 ∨ j = 3) (hs : S ⊆ range N) (hl : ∀ x ∈ S, (ps x).length = n)
    (hz : ((b^t)^32)^charge n ≤ Z) (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hps : ∀ x ∈ S, ∀ q ∈ ps x, Spread Z τ q)
    (hh : (b^t)^20*H ≤ R) (he : ∀ x ∈ S, Steps H (ps x))
    (hc : 2^n*A.card ≤ t/10) (hn : 2^n ≤ b^t)
    (hbd : ∀ i ∈ A, Strip.Place R N (b^(place s i)) (exponent s i))
    (hD : ∀ i ∈ A, exponent s i = j → P^2 ≤ b^(place s i)*b)
    (hgap : T*R^100 ≤ P^2 ∨ ∃ d U : ℕ, (b^t)^4 < d ∧ 0 < U ∧
      T = d*U ∧ ∀ i ∈ A, exponent s i = j → b^(place s i)*b ∣ U)
    {f : Family b} (hf : ∀ i, Contour.Bounded (f i)) :
    (∑ x ∈ S, total R ((b^t)^4) (j*P*(x:ℝ)^(j-1)/T) (ps x)
      (fun z => factors s A f ((x:ℤ)+P*z))) ≤ N*(1/((b^t:ℕ):ℝ)^8) := by
  have bp : 0 < b := by omega
  have bl := Nat.le_self_pow ht.ne' b
  have bu := bl.trans (Nat.le_self_pow (by decide : (20:ℕ) ≠ 0) _)
  have ub : 128 ≤ (b^t)^20 := (by omega : 128 ≤ b).trans bu
  have hs' := (card_le_card hs).trans_eq (card_range N)
  have hc' : 2^n*Fintype.card A ≤ t/10 := by simpa using hc
  have cap (i : A) (d : ℕ) : ‖liftMask (f i) d‖ ≤ 1 := hf i _
  simp_rw [strip_factors]
  refine total_bound (hb.trans bl) bp bu (hc'.trans (by omega)) hn (by omega) le_rfl hh hs'
    (strip_edges (fun i : A => hbd i i.property) ub hu hs P) cap _ _ hl he ?_
  intro a ha ha'
  refine strip_smooth hb ht ht' hu hr hrn hp hT hw hj hs hl hz hτ hps hc' ha ha'
    (h := fun i : A => exponent s i.val) (D := fun i => b^(place s i.val))
    (fun i => hD i i.property) ?_ (fun i => exponent_cases s i.val) cap (fun _ _ _ _ => rfl)
  rcases hgap with h|⟨d,U,hd,hU,e,hg⟩
  · exact Or.inl h
  exact Or.inr ⟨d,U,hd,hU,e,fun i => hg i i.property⟩

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.strip_total
