import UpperSlopeInput
import UpperSlopeAux
import UpperCost

/-!
# Simultaneous applicability of the shift and two-copy estimates

The arithmetic of a retained shift and the nuisance blocks supplies all
slope and intercept requirements for the finite linear window inequality.
-/
namespace Niceness.Audit.UpperSlope
open Finset Upper AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {X τ : ℝ} {R P Q K s S H D : ℕ} {x m d : ℤ}

structure Size (X τ : ℝ) (R Q K S H : ℕ) : Prop where
  sp : 256 ≤ S
  sx : (S:ℝ) ≤ X
  sm : S^10 ≤ Q
  ku : K^4 ≤ R
  short : 3*X^300*S^20 ≤ H
  long : 3*X^300*S^24 ≤ R
  permit : (K:ℝ) ≤ 8*S^3*τ
  cost : (K:ℝ)^2*(264/(S:ℝ)^4) ≤ τ

variable [NeZero Q]

theorem Blocks.admissible (z : Blocks P Q K s x) (hr : Retained R P Q m d)
    (size : Size X τ R Q K S H) (kp : 0<K) (wu : ∀ u, (z.W u:ℝ) ≤ 8*S^3*τ) (j : ℕ) :
    Upper.Admissible Q K R S H (R^20) s τ (264/(S:ℝ)^4) (z.family X R m d j) := by
  have sp := size.sp
  have rp := hr.large
  refine ⟨fun i _ => by simp [family],?_,?_,retained_relative hr kp size.ku x⟩
  · intro i hi hn w hw
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hw
    have h := (z.good hi hn).2.2 u (mem_univ _)
    simp only [possibleAH,z.width,family,lift_slope]
    exact ⟨z.pos u,wu u,z.β u i j,z.linear _ _ _,
      h.alternatives (by omega) size.sx (z.pos u) size.short⟩
  intro i hi hn
  have h := z.good hi hn
  apply Plain.rectangle _ _ (by omega) size.sx size.sm (by omega) size.long
  · simp only [family,lift_slope]
    exact h.1
  simp only [family,lift_slope]
  exact h.2.1

end
end Niceness.Audit.UpperSlope
