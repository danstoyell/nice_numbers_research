import PairedLayoutScale
import ProgressionFixed
import ProgressionOuter

/-! Numeric hypotheses for the paired estimate. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real Progression Many

def loss (b u : ℕ) : ℝ := 9*(count:ℝ)/(X b u:ℝ)^2

structure Budget (b u t M r G : ℕ) (B C D τ η E : ℝ) : Prop where
  scale : exp ((B+10)*b) ≤ ((b^u:ℕ):ℝ)
  dp : 0<D
  cost : 1 ≤ C
  gp : 0<G
  ep : 0 ≤ E
  clean : 3*(X b u:ℝ)^300 ≤ R b u*E
  lower : 1/(R b u:ℝ) ≤ τ
  upper : τ ≤ 1/128
  cap : 4*((b^t*b^u*H b u:ℕ):ℝ)/R b u ≤ 1
  endp : endpoint (depth r) * (4*((b^t*b^u*H b u:ℕ):ℝ)/R b u) ≤ 1
  hp : 0<η
  outer : 2*η+loss b u+(H b u:ℝ)/Y b u+1/(((R b u)^5:ℕ):ℝ) ≤ exp (-(B+10)*b)^4
  small : ∀ n ≤ count, ∀ m ≤ b, (C ^ (4*m))^(2^(depth r+n)) *
    allowance (R b u) M (b^t) (b^u) (H b u) ((b^t)^4) G (depth r) n
      τ E (exp (-D*b)) (1/((b^t:ℕ):ℝ)^8) ≤ η^(2^(depth r+n))

end Niceness.Audit.PairedLayout
