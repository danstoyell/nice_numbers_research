import UpperAverage
import UpperSlopeArc

/-!
# The explicit first-lift displacement for the upper cube window
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real UpperSlope AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R K P Q : ℕ} {m d : ℤ}

def first (P Q K : ℕ) (x : ℝ) (i : ℕ) : ℝ := K * ((x+P*i)^3 / Q)
def second (R P Q K : ℕ) (m d : ℤ) (x : ℝ) (i : ℕ) : ℝ :=
  K * ((x+P*i+(R:ℝ)^23*m*d)^3 / Q)

theorem retained_offset (kp : 0 < K) (x : ℝ) :
    Offset (R^20) K (first P Q K x) (second R P Q K m d x) (delta R P Q m d x) := by
  intro i _
  refine ⟨0,?_⟩
  unfold delta first second
  rw [← mul_sub,mul_div_cancel_left₀ _ (by positivity),sub_div,Int.cast_zero,add_zero]

theorem retained_arc (hr : Retained R P Q m d) (kp : 0 < K) (ku : K^4 ≤ R) (x : ℝ) :
    ArcBound (R^20) K (delta R P Q m d x) := by
  intro y
  exact hr.arc_bound kp ku x y

theorem retained_relative (hr : Retained R P Q m d) (kp : 0 < K) (ku : K^4 ≤ R) (x : ℝ) :
    ∃ φ, ArcBound (R^20) K φ ∧
      Offset (R^20) K (first P Q K x) (second R P Q K m d x) φ :=
  ⟨_,retained_arc hr kp ku x,retained_offset kp x⟩

end Niceness.Audit.Upper
