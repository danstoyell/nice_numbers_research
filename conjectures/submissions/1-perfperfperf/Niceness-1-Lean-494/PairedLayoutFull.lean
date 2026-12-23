import PairedLayoutCover
import PairedLayoutWeighted

/-! Central digits, before taking the two preliminary differences. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid Many
open scoped Classical
set_option maxRecDepth 8000

variable {b L u j a t m d k r : ℕ} [NeZero b] {f : Family b}

structure Full (b L u j a t : ℕ) (l : List (BandAB (P b L u))) : Prop where
  valid : ∀ D ∈ l, Valid b L u j a t D
  size : 4*l.length + 2 ≤ count

theorem Pick.full (p : Pick L u j a t) (hb : 1000 ≤ b)
    (hf : ∀ i, Contour.Bounded (f i)) (s : ℕ) :
    ∃ l, Full b L u j a t l ∧
      ∀ n : ℕ, mid b j a t (PairedLayout.target hf s j a t) l n = central hf s L u n := by
  let g := Core.weights 0 f hf
  let h := Core.weights s f hf
  rcases p.kind with rfl|rfl
  · obtain ⟨l,v,c,e⟩ := p.selected hb g
    obtain ⟨k,hk,eq⟩ := p.cover hb h (Or.inr rfl) le_rfl
      (le_refl (high L u 3)) (by simp)
    refine ⟨l++k,⟨fun D m => (List.mem_append.mp m).elim (v D) (hk.valid D),
      by rw [List.length_append];unfold count;have := hk.size;omega⟩,?_⟩
    intro n
    rw [central,← eq n,← e n]
    simp only [mid,value,List.map_append,List.prod_append,mul_assoc]
    rfl
  obtain ⟨l,v,c,e⟩ := p.selected hb h
  obtain ⟨k,hk,eq⟩ := p.cover hb g (Or.inl rfl) le_rfl
    (le_refl (high L u 2)) (by simp)
  refine ⟨l++k,⟨fun D m => (List.mem_append.mp m).elim (v D) (hk.valid D),
    by rw [List.length_append];unfold count;have := hk.size;omega⟩,?_⟩
  intro n
  rw [central,← eq n,← e n,mul_comm (value k n)]
  simp only [mid,value,List.map_append,List.prod_append,mul_assoc]
  rfl

end Niceness.Audit.PairedLayout
