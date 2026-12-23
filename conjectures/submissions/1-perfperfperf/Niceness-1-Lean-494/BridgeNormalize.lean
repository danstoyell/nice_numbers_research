import BridgeWeights
import PermBands

/-!
# Removing constant phases from a sparse system of masks
Each resulting system obeys the same exception count on every subinterval.
-/
noncomputable section
namespace Niceness.SparseWork
open Finset C3 Audit Audit.Joint
open scoped ComplexConjugate

variable {b : ℕ} {ρ : ℝ} {F : Circle.Masks b} {T : Finset (Fin b)}

theorem remove_phase (hb : 2 ≤ b) (hf : ∀ i, Contour.Bounded (F i))
    (hph : ∀ i ∉ T, Circle.Phased (F i)) (i : Fin b) :
    ∃ z : ℂ, ∃ g : ℕ → ℂ, ‖z‖ = 1 ∧ (∀ d < b, ‖g d‖ ≤ 1) ∧
      (i ∉ T → ∃ β : ℝ, g = betaAL β) ∧ ∀ d : Fin b, F i d = z * g d.val := by
  by_cases hi : i ∈ T
  · refine ⟨1, fun d => F i ⟨d%b,Nat.mod_lt _ (by omega)⟩, norm_one, fun _ _ => hf _ _,
      fun h => False.elim (h hi),?_⟩
    intro d
    simp [Nat.mod_eq_of_lt d.isLt]
  · obtain ⟨ξ,β,hξ,hg⟩ := hph _ hi
    refine ⟨ξ,betaAL (β/(2*Real.pi)),hξ,fun _ _ => beta_capAL _ _,fun _ => ⟨_,rfl⟩,?_⟩
    intro d
    rw [hg]
    unfold betaAL turnZ
    rw [show 2*Real.pi*(β/(2*Real.pi)*d.val) = β*d.val by field_simp]

def Represents (F : Circle.Masks b) (c : ℂ) (f : Masks) : Prop :=
  ∀ w : List ℕ, w.length = b → (∀ d ∈ w, d < b) →
    Contour.wordProduct F (Circle.sample b w) = c * readList f w

theorem skip_zero (f : Masks) : skip f 0 = f := by
  funext i
  simp [skip]

theorem normalize_words (hb : 2 ≤ b) (hf : ∀ i, Contour.Bounded (F i))
    (ht : (T.card:ℝ) ≤ ρ*b) (hph : ∀ i ∉ T, Circle.Phased (F i)) :
    ∃ f : Masks, ∃ c : ℂ, ‖c‖ = 1 ∧
      (∀ s L : ℕ, s+L ≤ b → FewMasks b L ρ (skip f s)) ∧ Represents F c f := by
  choose z g hz hcap hgood heq using remove_phase hb hf hph
  let f : Masks := fun i => if hi : i < b then g ⟨i,hi⟩ else fun _ => 0
  refine ⟨f,∏ i, z i,by rw [norm_prod]; simp [hz],?_,?_⟩
  · intro s L hL
    let I := (range L).filter fun i => s+i ∈ T.image Fin.val
    refine ⟨?_, I, filter_subset _ _, ?_, ?_⟩
    · intro i d hd
      simp only [skip,f]
      split
      · exact hcap _ _ hd
      · simp
    · have hI : I.card ≤ T.card := by
        apply le_trans _ (card_image_le (s := T) (f := Fin.val))
        exact card_le_card_of_injOn (fun i => s+i)
          (fun _ h => (mem_filter.mp h).2)
          (fun i _ j _ eq => Nat.add_left_cancel eq)
      exact (Nat.cast_le.mpr hI).trans ht
    · intro i hi hiI
      have hsi : s+i < b := by omega
      rw [skip, show f (s+i) = g ⟨s+i,hsi⟩ by simp [f,hsi]]
      apply hgood
      intro h
      exact hiI (mem_filter.mpr ⟨mem_range.mpr hi,mem_image.mpr ⟨_,h,rfl⟩⟩)
  · intro w hw hd
    rw [Contour.wordProduct,readList,hw,← Fin.prod_univ_eq_prod_range,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hi : i.val < w.length := hw.symm ▸ i.isLt
    have eq : (Circle.sample b w i).val = (w[i.val]?).getD 0 := by
      simp [Circle.sample,List.getElem?_eq_getElem hi,
        Nat.mod_eq_of_lt (hd w[i.val] (List.getElem_mem hi))]
    rw [heq,eq]
    simp [f,i.isLt]

end Niceness.SparseWork
