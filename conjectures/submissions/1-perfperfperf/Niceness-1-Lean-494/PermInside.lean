import PermSplice
import PermActual
import IntegralFourier

/-!
# Small masks inside the cores
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Joint Joint.Perm
open scoped ComplexConjugate

variable {p : Params} {b n ℓ : ℕ} {ε : ℝ}

abbrev Masks (b : ℕ) := Fin b → Fin b → ℂ
abbrev Valid (b n : ℕ) := len b (n^2) + len b (n^3) = b

def innerMasks (hl : Valid b n) (hr : Room p b n) (f : Masks b) : CoreMask p b n :=
  fun i => f (address hl hr i)

def outerValue (hl : Valid b n) (hr : Room p b n) (f : Masks b) :=
  ∏ i ∈ (slots (address hl hr))ᶜ, f i (sample b (word b 2 3 n) i)

def innerSlots (hl : Valid b n) (hr : Room p b n) (S : Finset (Fin b)) :=
  univ.filter fun i => address hl hr i ∈ S

def projectedProduct (p : Params) (b n : ℕ) (f : Masks b) :=
  ∑ z ∈ strings p b n, (weight p b n z:ℂ) *
    Contour.wordProduct f (sample b (rewritten p b n z))

theorem inner_count (hl : Valid b n) (hr : Room p b n) (S : Finset (Fin b)) :
    (innerSlots hl hr S).card + (S \ slots (address hl hr)).card = S.card := by
  have eq : (innerSlots hl hr S).map (address hl hr) = S ∩ slots (address hl hr) := by
    ext y
    simp only [innerSlots, slots,mem_inter,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨ha,⟨a,rfl⟩⟩
    · rintro ⟨ha,a,rfl⟩
      exact ⟨a,ha,rfl⟩
  rw [← card_map (f := address hl hr), eq, card_inter_add_card_sdiff]

theorem full_split (hl : Valid b n) (hr : Room p b n) (f : Masks b)
    (z : Fin (b^width p b n 2) × Fin (b^width p b n 3)) :
    Contour.wordProduct f (sample b (rewritten p b n (z.1.val,z.2.val))) =
      outerValue hl hr f * coreValue (innerMasks hl hr f) (unpack p b n z) := by
  rw [Contour.wordProduct, ← prod_mul_prod_compl (slots (address hl hr)),mul_comm]
  congr 1
  · unfold outerValue
    exact prod_congr rfl fun i hi => by rw [outside_read hl hr _ _ (mem_compl.mp hi)]
  · rw [slots, prod_map]
    simp only [inside_read,innerMasks,coreValue]

theorem inside_bound (hl : Valid b n) (hr : Room p b n)
    (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {f : Masks b} (hu : ∀ i, Contour.Bounded (f i))
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset (Fin b)) (hs : ∀ i ∈ S, Weak (f i) ε) :
    ‖projectedProduct p b n f‖ ≤ 4 * ε^((innerSlots hl hr S).card - 4*ℓ) := by
  have hc : ‖outerValue hl hr f‖ ≤ 1 := by
    rw [outerValue,norm_prod]
    exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hu _ _)
  exact projected_mask_bound hf hb hℓ h₂ h₃
    (U := innerMasks hl hr f) (fun i => hu _) h0 h1 (innerSlots hl hr S)
    (fun i hi => hs _ (mem_filter.mp hi).2) hc
    (f := fun z => Contour.wordProduct f (sample b (rewritten p b n z))) (full_split hl hr f)

theorem many_inside (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ b ≥ N, ∀ [NeZero b], ∀ p : Params, ∀ n ℓ : ℕ,
      ∀ hl : Valid b n, ∀ hr : Room p b n, b ∈ powTwoFamily →
      (height p b + 1)^4 ≤ b^ℓ → 2*ℓ ≤ width p b n 2 → 2*ℓ ≤ width p b n 3 →
      ∀ f : Masks b, (∀ i, Contour.Bounded (f i)) → ∀ S : Finset (Fin b),
        (∀ i ∈ S, Dual.gowersNorm 2 (f i) ≤ d) →
        ‖projectedProduct p b n f‖ ≤ 4 * ε^((innerSlots hl hr S).card - 4*ℓ) := by
  obtain ⟨d,hd,N,hN⟩ := real_fourier h0
  refine ⟨d,hd,N+2,?_⟩
  intro b hb inst p n ℓ hl hr hf hℓ h₂ h₃ f hu S hs
  exact inside_bound hl hr hf (by omega) hℓ h₂ h₃ hu h0.le h1 S
    (fun i hi => hN b (by omega) _ (hu i) (hs i hi))

end Niceness.Audit.Circle
