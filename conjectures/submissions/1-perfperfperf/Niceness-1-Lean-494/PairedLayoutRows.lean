import PairedLayoutCover
import PairedSlopeOrbit
import ProgressionWindow

/-! Explicit handling of the four copies of the central product. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid
open PairedSlope
open scoped Classical ComplexConjugate
set_option maxRecDepth 8000

variable {b L u j a t m d k r x h v : ℕ}

theorem four_mul (f g : ℤ → ℂ) (x h v : ℤ) :
    fourAB (fun n => f n*g n) x h v = fourAB f x h v*fourAB g x h v := by
  simp only [fourAB,map_mul];ring

theorem linear (D : BandAB m) (x z : ℤ) :
    lineAB D x z = digitAB D (x+m*z) := by
  rw [digitAB,linearAB D.pos D.fits _ _ _ D.power];rfl

theorem copies (l : List (BandAB m)) (x h v z : ℤ) :
    removeAH (l.flatMap (copiesAH h v)) x z = fourAB (value l) (x+m*z) h v := by
  induction l with
  | nil => simp [removeAH,fourAB,value]
  | cons D l ih =>
    rw [List.flatMap_cons,show value (D::l)=(fun n => digitAB D n * value l n)
      by funext n;simp [value],four_mul,← ih]
    rw [show ∀ a c : List (BlockAH m), removeAH (a++c) x z = removeAH a x z*removeAH c x z
      from fun a c => by simp [removeAH],copies_valAH]
    simp only [linear,fourAB]
    rw [add_right_comm x (m*z) h,add_right_comm x (m*z) v,add_right_comm (x+v) (m*z) h]

variable [NeZero b]

def principal (p : Pick L u j a t) (f : ZMod (b^t) → ℂ) (hf : boundedAE f) :
    BandAB (P b L u) where
  start := b^a
  width := b^t
  degree := j
  pos := pow_pos (NeZero.pos b) _
  fits := by
    rw [P,← pow_add,← pow_mul,mul_comm (base L u)]
    exact pow_dvd_pow _ (p.top.trans (p.levels _))
  power := p.kind
  weight n := f n
  cap _ := hf _

def rows (p : Pick L u j a t) (f : ZMod (b^t) → ℂ) (hf : boundedAE f)
    (l : List (BandAB (P b L u))) (h v : ℕ) : List (BlockAH (P b L u)) :=
  ⟨principal p f hf,v,true⟩ :: ⟨principal p f hf,(v:ℤ)+h,false⟩ :: l.flatMap (copiesAH h v)

theorem rows_length (p : Pick L u j a t) (f : ZMod (b^t) → ℂ) (hf : boundedAE f)
    (l : List (BandAB (P b L u))) (h v : ℕ) :
    (rows p f hf l h v).length = 4*l.length+2 := by
  simp [rows,List.length_flatMap,copiesAH,mul_comm]

theorem rows_val (p : Pick L u j a t) (f : ZMod (b^t) → ℂ) (hf : boundedAE f)
    (l : List (BandAB (P b L u))) (x h v : ℕ) (z : ℤ) :
    Upper.nuisance ((rows p f hf l h v).map fun w => w.win x) z =
      conj (readTarget b j a t f ((x:ℤ)+P b L u*z+v)) *
        (readTarget b j a t f ((x:ℤ)+P b L u*z+v+h) *
          fourAB (value l) ((x:ℤ)+P b L u*z) h v) := by
  rw [← copies]
  simp only [Upper.nuisance,rows,List.map_cons,List.prod_cons,BlockAH.value,linear,
    Bool.false_eq_true,↓reduceIte]
  rw [add_right_comm (x:ℤ) (P b L u*z) (v:ℤ),add_right_comm ((x:ℤ)+v) (P b L u*z) (h:ℤ),
    add_assoc (x:ℤ) (v:ℤ) (h:ℤ)]
  simp only [removeAH,List.map_map,Function.comp_def,readTarget,digitAB,principal]

end Niceness.Audit.PairedLayout
