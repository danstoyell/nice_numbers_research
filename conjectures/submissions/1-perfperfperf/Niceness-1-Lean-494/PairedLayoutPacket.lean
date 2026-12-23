import PairedLayoutChoice

/-! Passing the packet inequality to the selected target. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open AuxNiceness.C3.Cost.Carry (wordW)
open scoped Classical

variable {b u j t a s c m : ℕ} [NeZero b] {f : Family b} {C : Finset (Fin b)} {lam D : ℝ}

def origin (s j : ℕ) := if j=2 then 0 else s

def target (hf : ∀ i, Contour.Bounded (f i)) (s j a t : ℕ) :=
  wordW b t (sliceAI (Core.weights (origin s j) f hf) a)

theorem target_cap (hf : ∀ i, Contour.Bounded (f i)) (s j a t : ℕ) :
    boundedAE (target hf s j a t) :=
  UpperLayout.word_cap _ _ _

theorem packet (hf : ∀ i, Contour.Bounded (f i))
    (hsize : C.card ≤ (4*c+2)*(inside C s j a t).card)
    (den : lam*b ≤ C.card)
    (hp : PacketSmall m (lam/(4*c+2)) D C f) {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ m) :
    Dual.gowersNorm n (target hf s j a t) ≤ Real.exp (-D*b) := by
  let I := inside C s j a t
  have card : lam/(4*c+2)*b ≤ I.card := by
    have h : lam*b ≤ (4*(c:ℝ)+2)*I.card := den.trans (by exact_mod_cast hsize)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (I.card:ℝ)]
    exact h
  rw [target,UpperLayout.packet_norm]
  refine hp n hn hu _ _ ?_ I (filter_subset _ _) card ?_
  · intro k x
    exact (Core.weights (origin s j) f hf).cap _ _ x.isLt
  intro k hk
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_filter.mp hk).2
  obtain ⟨hi,ji⟩ := mem_filter.mp hi
  have eq : origin s j+(a+k) = i.val := by
    rw [← e,← ji];unfold origin exponent place;split_ifs <;> omega
  have lt : origin s j+(a+k) < b := eq.trans_lt i.isLt
  refine ⟨i,hi,?_⟩
  change Core.restrict (Core.weights (origin s j) f hf).f (a+k) = _
  rw [Core.restrict_weights hf lt]
  exact congrArg f (Fin.ext eq)

end Niceness.Audit.PairedLayout
