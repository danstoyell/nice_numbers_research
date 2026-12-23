import ManyRetain

/-! # Reduction of the paired and successive window estimates to localized products -/
noncomputable section
namespace Niceness.Audit.Many
open Niceness.Audit.Circle Finset Real
open scoped Classical

/-- Only bounded-cost masks remain in the prior region up to a sparse set.
All nonsparse arguments have simultaneous narrow fractional-part windows.
The scalar factor has coefficient mass at most one on every progression. -/
def LocalizedStep (P Q : Region) (r : ℕ) : Prop :=
  ∃ t : ℕ, ∃ ν : ℝ, 0 < ν ∧ ∀ lam B C : ℝ, 0 < lam → 0 < B → 1 ≤ C →
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      ∀ s : ℕ, (band b s).Nonempty →
      ∀ f : Family b, (∀ i, Contour.Bounded (f i)) →
      ∀ S : Finset (Fin b), lam*b ≤ S.card → (∀ i ∈ S, Q b s i ∧ ¬ P b s i) →
      ∀ T : Finset (Fin b), (T.card:ℝ) ≤ ν*b → (∀ i ∉ T, P b s i → Cost r C (f i)) →
      PacketSmall t κ D S f →
      ∀ W : ℤ → ℂ, Localized r s T W → ‖weighted s f W‖ ≤ exp (-B*b)*(A b).card

theorem LocalizedStep.transition {P Q : Region} {r : ℕ} (h : LocalizedStep P Q r) :
    Transition P Q r := by
  obtain ⟨t,ν,hν,hmain⟩ := h
  refine ⟨t,ν/2,by positivity,?_⟩
  intro lam B C hl hB hC
  obtain ⟨H,hH,M,hM⟩ := exceptional_roots (by positivity : 0 < ν/2) (by positivity : 0 < B+1)
  let a := 16*H + 2*2^(Depth.totalDirections r+3)
  have ha : 16*H ≤ a := Nat.le_add_right _ _
  have inst : NeZero a := ⟨by omega⟩
  have ha' : 2/(a:ℝ) ≤ 1/2^(Depth.totalDirections r+3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (Nat.le_add_left _ _ : 2*2^(Depth.totalDirections r+3) ≤ a)
  obtain ⟨κ,D,hκ,hD,N,hN⟩ := hmain lam (B+1+(a:ℝ)^2) C hl (by positivity) hC
  refine ⟨κ,D,hκ,hD,N+M+2,?_⟩
  intro b hf hb _ s f hc S hs hS T ht hT hpacket
  by_cases hne : (band b s).Nonempty
  · obtain ⟨u,hu⟩ := arg_grids hf hne
    apply retain_band (by omega) hf hne hH ha hc hu (hM b hf (by omega))
    intro j hj
    have hsize : ((T ∪ exceptions j).card:ℝ) ≤ ν*b := by
      have hcount : ((exceptions j).card:ℝ) < ν/2*b :=
        lt_of_not_ge (fun h => not_le_of_gt hj (Nat.ceil_le.mpr h))
      apply (Nat.cast_le.mpr (card_union_le _ _)).trans
      rw [Nat.cast_add]
      linarith
    apply hN b hf (by omega) s hne f hc S hs hS _ hsize _ hpacket _
      (piece_localized hu ha' j subset_union_right)
    intro i hi
    exact hT i (fun hi' => hi (mem_union_left _ hi'))
  unfold Bound bandSum
  rw [not_nonempty_iff_eq_empty.mp hne,sum_empty,norm_zero]
  positivity

theorem actual_many_localized {a ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (top : Top (upper ε))
    (paired : ∀ r, LocalizedStep (upper ε) (middle a) r)
    (strips : ∀ x, 0 < x → x < 1 → ∀ r, LocalizedStep (middle x) (middle (stripNext x)) r) :
    ActualMany :=
  actual_many ha ha' top (fun r => (paired r).transition)
    (fun x hx hx' r => (strips x hx hx' r).transition)

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.actual_many_localized
