import UpperLayoutFour
import UpperFinal
import BucketColumn

/-!
# From an exposed packet norm to the retained cell estimate

This is a direct interface to the bucket reduction. In particular
the four products here evaluate the original digits of both powers.
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 4000

variable {b L g t j m d x : ℕ} [NeZero b] {τ η : ℝ}

theorem Pick.cell (p : Pick L g t j) (hb : 1000 ≤ b) (dy : UpperSlope.Dyadic b)
    (f h : WeightsAI b)
    (hc : Upper.Cell (b^g) (period b L g) (width b L g) (m*d))
    (hi : x+width b L g ≤ period b L g)
    (ha : b^g ≤ m*d) (mf : ¬ b^g ∣ m) (df : ¬ b^g ∣ d)
    (tl : 1/((b^t:ℕ):ℝ) ≤ τ) (tu : τ≤1/128)
    (hv : Dual.gowersNorm (directions L g t j+2) (target h L g t j) ≤ τ)
    (ep : 0<η) (small : UpperSlope.coefficient (directions L g t j)*τ ≤ η^(2^(directions L g t j))) :
    Bucket.moment (b^g) (period b L g) ((b^g)^20) (width b L g) (m*d) x (central f h L g)
    ≤ width b L g * ((((b^g)^20:ℕ):ℝ))^2 * (b^g:ℕ) *
       (3*η + ((directions L g t j:ℝ)+4)*(3072*τ)) := by
  have hq : b^top L g t j = b^digits L g t j * b^start L g t j := by
    rw [top,pow_add,mul_comm]
  have hk : b^digits L g t j ≤ b^t := Nat.pow_le_pow_right (NeZero.pos b) (min_le_left _ _)
  have hs : 0 < directions L g t j := Nat.mul_pos (by decide) (p.toScale.number j).1
  have h0 := Upper.cell_actual (bands_valid f h p.toScale j)
    (p.window hb) hc hi ha (dy.pow _) (dy.pow _) (dy.pow _) (p.toScale.ceiling (NeZero.pos b))
    hk mf df hq hs tl tu (target_cap h L g t j) hv ep small
  simpa only [Bucket.moment,Bucket.four,Upper.loc,Upper.step, four f h p] using h0

end Niceness.Audit.UpperLayout
