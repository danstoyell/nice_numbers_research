import ParticleActual

/-! The paired sparse estimate with the original coordinate set and arbitrary exceptions. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Progression Many
open scoped Classical
variable {b s u j a t r : ℕ} [NeZero b] {τ : ℝ} {T : Finset (Fin b)} {f : Family b}

theorem cancel (p : Pick (rootLen b) u j a t) (hb : 1000 ≤ b)
    (hw : ∀ n ≤ count, 32*t*charge (depth r+n) ≤ u)
    (hc : ∀ n ≤ count, 40*2^(depth r+n)*T.card ≤ t)
    (hp : ∀ n ≤ count, 2^(depth r+n) ≤ b)
    (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hf : ∀ i, Contour.Bounded (f i)) : Cancel s u j a t r T f τ := by
  intro n hn d hd _ v hv _ A hA
  have h : 10*(2^(depth r+n)*Fintype.card (Vertex × (strip b s (rootLen b) u ∩ T : Finset _))) ≤ t := by
    rw [Fintype.card_prod,Fintype.card_coe,show Fintype.card Vertex = 4 by decide]
    apply le_trans _ (hc n hn)
    rw [show 10*(2^(depth r+n)*(4*(strip b s (rootLen b) u ∩ T).card)) =
      40*2^(depth r+n)*(strip b s (rootLen b) u ∩ T).card by ring]
    exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)
  exact Particle.actual p hb (by unfold rootLen; omega) (hw _ hn) h (hp _ hn)
    hA hτ (mem_range.mp hd) (mem_range.mp hv) inter_subset_left hf

end Niceness.Audit.PairedLayout

#print axioms Niceness.Audit.PairedLayout.cancel
