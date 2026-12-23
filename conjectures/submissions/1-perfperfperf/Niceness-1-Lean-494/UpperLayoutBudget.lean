import UpperLayoutScale
import UpperSlopeIntegrate

/-! The numerical hypotheses on the energy and the cell moment. -/
noncomputable section
namespace Niceness.Audit.UpperLayout

structure Budget (b t : ℕ) (D τ η y : ℝ) : Prop where
  norm : Real.exp (-D*b) ≤ τ
  lower : 1/((b^t:ℕ):ℝ) ≤ τ
  upper : τ≤1/128
  ep : 0<η
  small : ∀ n ≤ 4*count, UpperSlope.coefficient n * τ ≤ η^(2^n)
  total : 3*η+((4*count:ℕ)+4:ℝ)*(3072*τ) ≤ y^4

end Niceness.Audit.UpperLayout
