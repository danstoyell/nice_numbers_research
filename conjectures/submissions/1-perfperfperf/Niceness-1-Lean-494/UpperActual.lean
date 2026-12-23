import UpperBand
import UpperDigit

/-! # Original, unlinearized products on the four lifts -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset
open scoped ComplexConjugate

def originalFour {K s : ℕ} (P Q : ℕ) (l : Fin s → Band) (f : ZMod K → ℂ)
    (x v : ℤ) (j i : ℕ) (z : ℤ) : ℂ :=
  (∏ u : Fin s, (l u).factor P x v i j z) *
    (actualPair Q f (UpperSlope.lift P x i) v z *
      conj (actualPair Q f (UpperSlope.lift P x j) v z))

end Niceness.Audit.Upper
