import CarryStep

/-! # Telescoping the phase response over all vertices -/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {s b : ℕ} {μ : ℂ} {c d : State s} {A : Face s}

def size (c : State s) := ∑ A, c A
def scale (μ : ℂ) (c : State s) := ∏ A, signed A (μ^c A)

theorem size_bound (hc : legal c) : size c ≤ 2^s*s := by
  have h := sum_le_card_nsmul (univ : Finset (Face s)) c s (fun A _ =>
    (hc A).trans (by simpa using card_le_univ A))
  simpa [size, Face] using h

theorem dec_state (hc : legal c) (hn : c ≠ 0) :
    ∃ d, legal d ∧ size d + 1 = size c ∧ ∃ A, Inc d c A := by
  obtain ⟨A,hA⟩ := Function.ne_iff.mp hn
  change c A ≠ 0 at hA
  let d := Function.update c A (c A - 1)
  refine ⟨d,?_,?_,A,?_,?_⟩
  · intro B
    by_cases h : B = A
    · subst B
      simp [d]
      exact (hc A).trans (Nat.le_succ _)
    · rw [show d B = c B by simp [d,h]]
      exact hc B
  · rw [size,size,← add_sum_erase _ d (mem_univ A), ← add_sum_erase _ c (mem_univ A)]
    have he : ∑ B ∈ univ.erase A, d B = ∑ B ∈ univ.erase A, c B :=
      sum_congr rfl fun B hB => Function.update_of_ne (mem_erase.mp hB).1 _ _
    rw [he, show d A = _ from Function.update_self _ _ _]
    omega
  · simp [d, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hA)]
  · intro B h
    simp [d,h]

theorem scale_inc (hi : Inc c d A) :
    scale μ d = signed A μ * scale μ c := by
  rw [scale, scale, ← mul_prod_erase _ _ (mem_univ A), ← mul_prod_erase
    (univ : Finset (Face s)) (fun B => signed B (μ^c B)) (mem_univ A),
    hi.1, pow_succ', signed_mul, mul_assoc]
  have he : ∏ B ∈ univ.erase A, signed B (μ^d B) =
      ∏ B ∈ univ.erase A, signed B (μ^c B) :=
    prod_congr rfl fun B hB => by rw [hi.2 B (mem_erase.mp hB).1]
  rw [he]

variable [NeZero b] {g : Fin b → ℂ} {v : State s → ℂ} {δ : ℝ}

theorem scale_response (hg : UnitMask g) (hv : Cap v)
    (hμ : ‖μ‖ = 1) (hstep : Step g μ δ) (hc : legal c) :
    ‖op g v c - scale μ c * op g v 0‖ ≤ size c * (2/b + δ) := by
  induction c using WellFounded.induction (measure (size (s := s))).wf with
  | h c ih =>
    by_cases hz : c = 0
    · subst c
      simp [size, scale, signed]
    obtain ⟨d,hd,he,A,hi⟩ := dec_state hc hz
    have hy := ih d (show size d < size c by omega) hd
    rw [scale_inc hi, mul_assoc, ← he, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (signed A μ * op g v d) _).trans
    rw [← mul_sub, norm_mul, signed_norm, hμ, one_mul]
    exact add_le_add (step_op hg hv hd hc hi hstep) hy

end Niceness.Audit.Carry
