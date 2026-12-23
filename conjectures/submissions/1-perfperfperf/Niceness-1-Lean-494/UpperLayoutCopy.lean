import UpperLayoutValid

/-!
# Exact identification of all four copies of a nuisance block
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 4000

def tagged (B : Upper.Band) (other shifted : Bool) : Upper.Band where
  a := B.a
  D := B.D
  width := B.width
  other := other
  shifted := shifted
  val n := if other = shifted then B.val n else conj (B.val n)
  bound n := by split_ifs <;> simpa using B.bound n

def copy (B : Upper.Band) (u : Fin 4) :=
  ![tagged B false false, tagged B false true, tagged B true false, tagged B true true] u

theorem copy_valid {B : Upper.Band} {R P Q K S : ℕ} (h : B.Valid R P Q K S) (u : Fin 4) :
    (copy B u).Valid R P Q K S := by
  have v (o e : Bool) : (tagged B o e).Valid R P Q K S := ⟨h.dp,h.wp,h.wu,h.kind⟩
  fin_cases u <;> exact v _ _

theorem factor (B : Upper.Band) (o e : Bool) (P x v i j z : ℕ) :
    (tagged B o e).factor P x v i j z =
    let n := x+z+P*(if o then j else i)+(if e then v else 0)
    if o=e then read B n else conj (read B n) := by
  let b := tagged B o e
  let n := x+z+P*(if o then j else i)+(if e then v else 0)
  have eq : (b.base P x v i j:ℝ)+z = (n:ℝ) := by
    unfold Upper.Band.base Upper.Band.anchor Upper.Band.hop UpperSlope.lift b n
    simp only [tagged]
    cases o <;> cases e <;> simp <;> ring
  have r : floorAD b.width (b.actual P x v i j z) = windowAB B.D B.width (n^B.a:ℕ) := by
    simp only [floorAD,Upper.Band.actual,Int.cast_natCast,eq,← Nat.cast_pow,
      Int.floor_div_natCast,Int.floor_natCast]
    rfl
  change b.val (floorAD b.width (b.actual P x v i j z)) = _
  rw [r]
  rfl

theorem copies (B : Upper.Band) (P x v i j z : ℕ) :
    (∏ u, (copy B u).factor P x v i j z) =
    Bucket.pair (read B) v (x+z+P*i) * conj (Bucket.pair (read B) v (x+z+P*j)) := by
  rw [Fin.prod_univ_four]
  change (tagged B false false).factor P x v i j z * (tagged B false true).factor P x v i j z *
    (tagged B true false).factor P x v i j z * (tagged B true true).factor P x v i j z = _
  rw [factor,factor,factor,factor]
  simp [Bucket.pair,mul_assoc]

theorem actual_target {K : ℕ} (P Q : ℕ) (f : ZMod K → ℂ) (x v i z : ℕ) :
    Upper.actualPair Q f (UpperSlope.lift P x i) v z =
    Bucket.pair (targetDigit Q f) v (x+z+P*i) := by
  unfold Upper.actualPair Upper.original Bucket.pair targetDigit
  rw [show UpperSlope.lift P x i+0+z = ((x+z+P*i:ℕ):ℤ) by unfold UpperSlope.lift;push_cast;ring,
    show UpperSlope.lift P x i+v+z = ((x+z+P*i+v:ℕ):ℤ) by unfold UpperSlope.lift;push_cast;ring]

end Niceness.Audit.UpperLayout
