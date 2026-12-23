import ManyRegion

/-! # Finite product induction on canonical square and cube words
Positions have the same addresses for every root in a band. Positions
above the leading digit are never counted.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real Niceness.Audit.Circle Joint
open scoped Classical

def middle (a : ℝ) : Region := fun b s i =>
  if i.val < s then i.val ∉ stripOutside (rootLen b) 2 a
  else i.val - s ∉ stripOutside (rootLen b) 3 a

def upper (ε : ℝ) : Region := fun b s i =>
  s ≤ i.val ∧ |(((i.val-s : ℕ) : ℝ)+1) / rootLen b - 2| ≤ ε

theorem outside_count (b s : ℕ) (a : ℝ) (S : Finset (Fin b)) :
    ((S.filter fun i => ¬ middle a b s i).card : ℝ) ≤
      (stripOutside (rootLen b) 2 a).card + (stripOutside (rootLen b) 3 a).card := by
  let T := S.filter fun i => ¬ middle a b s i
  have h₂ : (T.filter (fun i => i.val < s)).card ≤ (stripOutside (rootLen b) 2 a).card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    obtain ⟨h,hi⟩ := mem_filter.mp hi
    simpa [middle,hi] using (mem_filter.mp h).2
  have h₃ : (T.filter (fun i => ¬ i.val < s)).card ≤ (stripOutside (rootLen b) 3 a).card := by
    apply card_le_card_of_injOn (fun i => i.val - s)
    · intro i hi
      obtain ⟨h,hi⟩ := mem_filter.mp hi
      simpa [middle,hi] using (mem_filter.mp h).2
    · intro i hi j hj eq
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      change i.val - s = j.val - s at eq
      omega
  have h := Nat.add_le_add h₂ h₃
  rw [card_filter_add_card_filter_not] at h
  exact_mod_cast h

theorem actual_of_middle {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (initial : Covered (middle a))
    (step : ∀ x, 0 < x → x < 1 → ∀ r, Next (middle x) (middle (stripNext x)) r) :
    ActualMany := by
  have all (n : ℕ) : Covered (middle (stripDepth a n)) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      obtain ⟨hx,hx'⟩ := strip_depth_unit ha ha' n
      exact covered_next ih (step _ hx hx')
  intro lam rate hl hr
  obtain ⟨n,B,hB⟩ := strip_finite_cover ha ha' hl
  let x := stripDepth a n
  obtain ⟨r,hp⟩ := all n
  obtain ⟨δ,hδ,N,hN⟩ := hp (lam/2) rate (by positivity) hr
  refine ⟨r,δ,hδ,max B N,?_⟩
  intro b hf hb inst s f hu S hs hS
  obtain ⟨hBb,hNb⟩ := max_le_iff.mp hb
  let T := S.filter (middle x b s)
  have hsize : lam/2*b ≤ T.card := by
    have he : (T.card:ℝ) + (S.filter fun i => ¬ middle x b s i).card = S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) (p := middle x b s)
    have he' := (outside_count b s x S).trans_lt (hB b hBb).2.1
    linarith
  exact hN b hf hNb s f hu T hsize fun i hi =>
    ⟨(mem_filter.mp hi).2,hS i (mem_filter.mp hi).1⟩

theorem actual_of_windows {a ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (top : Covered (upper ε))
    (paired : ∀ r, Next (upper ε) (middle a) r)
    (strips : ∀ x, 0 < x → x < 1 → ∀ r, Next (middle x) (middle (stripNext x)) r) :
    ActualMany :=
  actual_of_middle ha ha' (covered_next top paired) strips

end Niceness.Audit.Many
