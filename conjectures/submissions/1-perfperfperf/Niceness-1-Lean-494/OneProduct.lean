import MiddlePrior
import ManyConclusion

/-! # A single unproved cancellation statement, restricted to the remaining positions -/
noncomputable section
namespace Niceness.Audit
open Finset Real Niceness.Audit.Circle
open scoped Classical

theorem of_many (h : ActualMany) : Niceness.conj1 :=
  of_original_products Core.actual_far h

def Remaining : Prop :=
  ∀ lam B : ℝ, 0 < lam → 0 < B →
    ∃ t : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      Many.Local (fun b s i => ¬Core.middle b s i) b t lam B d

theorem of_remaining (h : Remaining) : Niceness.conj1 := by
  apply of_many
  intro lam B hl hb
  obtain ⟨t,d,hd,N,hN⟩ := h (lam/2) B (by positivity) hb
  obtain ⟨a,ha,M,hM⟩ := Core.prior (lam/2) B (by positivity) hb
  refine ⟨max Core.order t,min a d,lt_min ha hd,N+M,?_⟩
  intro b hf hsize inst s f hc S hden hS
  have he : ((S.filter (Core.middle b s)).card : ℝ) +
      (S.filter (fun i => ¬Core.middle b s i)).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (p := Core.middle b s)
  by_cases hleft : lam/2*b ≤ (S.filter (Core.middle b s)).card
  · apply hM b hf (by omega) s f hc _ hleft
    intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    exact ⟨hm,fun j hj u => (hS i hi j hj (u.trans (le_max_left _ _))).trans (min_le_left _ _)⟩
  have hright : lam/2*b ≤ (S.filter (fun i => ¬Core.middle b s i)).card := by linarith
  apply hN b hf (by omega) s f hc _ hright
  intro i hi
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  exact ⟨hm,fun j hj u => (hS i hi j hj (u.trans (le_max_right _ _))).trans (min_le_right _ _)⟩

end Niceness.Audit
#print axioms Niceness.Audit.of_remaining
