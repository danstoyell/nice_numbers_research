import PairedLayoutBound

/-! Full paired-window reduction to the numerical budget and sparse Fourier test. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real Many Progression Niceness.Audit.Circle
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {b u t c r s : ℕ} [NeZero b] {f : Family b} {W : ℤ → ℂ}
  {B C D τ η E lam : ℝ} {T S : Finset (Fin b)}

theorem final (l : Scale (rootLen b) u) (tp : 0<t) (tu : t≤u)
    (cap : rootLen b ≤ c*t) (hb : 1000 ≤ b) (pow : b ∈ powTwoFamily)
    (hs : (band b s).Nonempty) (hf : ∀ i, Contour.Bounded (f i))
    (den : lam*b ≤ S.card) (lp : 0<lam)
    (des : ∀ i ∈ S, middle radius b s i ∧ ¬upper UpperLayout.radius b s i)
    (cost : ∀ i ∉ T, upper UpperLayout.radius b s i → Cost r C (f i))
    (hp : PacketSmall (order r) (lam/(4*c+2)) D S f)
    (hw : Localized r s T W)
    (enough : ∀ j a, Pick (rootLen b) u j a t →
      ∃ G, Budget b u t (Q b (rootLen b) u a t) r G B C D τ η E ∧ Cancel s u j a t r T f τ) :
    ‖weighted s f W‖ ≤ exp (-B*b)*(A b).card := by
  have cp : S.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) den))
  obtain ⟨j,a,p,sz⟩ := l.choose tp tu cap pow hs S cp des
  obtain ⟨G,z,cancel⟩ := enough j a p
  obtain ⟨bands,valid,e⟩ := p.full hb hf s
  have norm := packet hf sz den hp (n:=depth r+(4*bands.length+2)+2)
    (by omega) (by unfold order;have := valid.size;omega)
  have bound := valid.bound p hb hf hw cost (target hf s j a t) (target_cap hf s j a t)
    norm z cancel
  exact l.weighted_bound hf pow hs hb z.scale W _ hw.1 e bound

end Niceness.Audit.PairedLayout

#print axioms Niceness.Audit.PairedLayout.final
