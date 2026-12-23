import ParticleLift
import PairedLayoutInput

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid Many PairedLayout
open scoped Classical ComplexConjugate

variable {b s L u t j a n d v : ℕ} [NeZero b]
    {I : Finset (Fin b)} {S : Finset ℕ} {τ : ℝ} {ps : ℕ → List LawAE}

theorem actual (p : Pick L u j a t) (hb : 1000 ≤ b) (hl : L ≤ b)
    (hw : 32*t*charge n ≤ u) (hc : 10*(2^n*Fintype.card (Vertex × I)) ≤ t)
    (hbig : 2^n ≤ b) (hs : S ⊆ range (P b L u))
    (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hd : d < (R b u)^5) (hv : v < Y b u)
    (hI : I ⊆ strip b s L u) {f : Family b} (hf : ∀ i, Contour.Bounded (f i)) :
    Cancellation (b^t) (b^u) (H b u) (R b u) ((b^t)^4) n τ S
      (fun x => PairedSlope.numerator j x/(PairedLayout.Q b L u a t:ℝ))
      (PairedLayout.sparse s I f (P b L u) (P₀ b L u*d) v)
      ((P b L u:ℝ)*(1/((b^t:ℕ):ℝ)^8)) := by
  have bp : 0<b := by omega
  have bt := Nat.le_self_pow p.tp.ne' b
  have tu := p.tu
  have room := p.room
  have up := p.up
  have hk : (b^t)^20 ≤ b^(4500*u) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right bp (by omega)
  have hh : (b^t)^20 * (b^t*b^u*H b u) ≤ R b u := by
    rw [H,R,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right bp (by unfold step;omega)
  have hn : 2^n * Fintype.card (Vertex × I) ≤ b^t := by
    have h := p.lower
    omega
  have eq : PairedLayout.sparse s I f (P b L u) (P₀ b L u*d) v =
      fun x => rawGroup b (values f I) (input s (P b L u) (P₀ b L u*d:ℕ) v I x) := by
    funext x z
    exact four f s _ _ _ I x z
  intro qs hlen hp hq
  rw [eq]
  have angle : (fun x => PairedSlope.numerator j x/(PairedLayout.Q b L u a t:ℝ)) = slope b L u j a t := by
    funext x
    simp [PairedSlope.numerator,slope]
  rw [angle]
  exact total_bound (hb.trans bt) bp (Nat.le_self_pow (by omega) _) hn (hbig.trans bt)
    (pow_pos bp _) hk hh ((card_le_card hs).trans (card_range _).le)
    (edges p.toScale hb hs hI _ _) (caps hf I) _ qs hlen hq
    (lifted p hb hl hw hc hs hlen hτ hp hd hv hI hf)

end Niceness.Audit.Particle
#print axioms Niceness.Audit.Particle.actual
