import UpperCoefficient
import UpperSlopeInput

/-! # Nuisance windows at the four lifts -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

structure Band where
  a : ℕ
  D : ℕ
  width : ℕ
  other : Bool
  shifted : Bool
  val : ℤ → ℂ
  bound : ∀ z, ‖val z‖ ≤ 1

variable {R P Q K S s : ℕ}

namespace Band

def top (b : Band) := b.D * b.width

structure Valid (b : Band) (R P Q K S : ℕ) : Prop where
  dp : 0 < b.D
  wp : 0 < b.width
  wu : b.width ≤ S
  kind : (b.a = 2 ∧ squareRange R P b.D) ∨
    (b.a = 3 ∧ cubeRange R P b.D ∧ P * R^23 ≤ b.D ∧
      (P^2 ∣ b.top ∨ b.top ∣ P^2) ∧
      ((b.top ∣ Q ∧ b.top*K ∣ Q) ∨ (Q ∣ b.top ∧ Q*b.width ≤ b.top)))

def anchor (b : Band) (P : ℕ) (x : ℤ) (i j : ℕ) : ℤ :=
  UpperSlope.lift P x (if b.other then j else i)

def hop (b : Band) (v : ℤ) : ℤ := if b.shifted then v else 0
def drift (b : Band) (P : ℕ) (v : ℤ) : ℤ := if P^2 < b.top then 0 else b.hop v

def base (b : Band) (P : ℕ) (x v : ℤ) (i j : ℕ) := b.anchor P x i j + b.hop v

def beta (b : Band) (P : ℕ) (x v : ℤ) (i j : ℕ) : ℝ :=
  if b.a = 2 then 2*(b.base P x v i j:ℝ)/b.top
  else 3*((b.anchor P x i j + b.drift P v:ℤ):ℝ)^2/b.top

def win (b : Band) (P : ℕ) (x v : ℤ) (i j : ℕ) : WindowAD where
  width := b.width
  slope := b.width * b.beta P x v i j
  offset := (b.base P x v i j:ℝ)^b.a/b.D
  factor := b.val
  cap := b.bound

def actual (b : Band) (P : ℕ) (x v : ℤ) (i j : ℕ) (z : ℤ) : ℝ :=
  ((b.base P x v i j:ℝ)+z)^b.a/b.D

def factor (b : Band) (P : ℕ) (x v : ℤ) (i j : ℕ) (z : ℤ) : ℂ :=
  b.val (floorAD b.width (b.actual P x v i j z))

variable {b : Band}

theorem kind (h : b.Valid R P Q K S) (x v : ℤ) (j : ℕ) :
    UpperSlope.Nuisance P Q K b.width x (fun i => b.beta P x v i j) := by
  by_cases other : b.other
  · have he : (fun i => b.beta P x v i j) = (fun i : ℕ => 0*i+b.beta P x v 0 j) := by
      funext i
      simp [beta,base,anchor,other]
    rw [he]
    exact UpperSlope.Nuisance.affine _ _
  rcases h.kind with ⟨ha,_⟩ | ⟨ha,_,_,hd,he⟩
  · have hβ : (fun i => b.beta P x v i j) =
        (fun i : ℕ => (2*(P:ℝ)/b.top)*i+2*(x+(b.hop v:ℝ))/b.top) := by
      funext i
      simp only [beta,ha,↓reduceIte,base,anchor,other,UpperSlope.lift]
      push_cast
      ring
    rw [hβ]
    exact UpperSlope.Nuisance.affine _ _
  · have hβ : (fun i => b.beta P x v i j) =
        UpperSlope.cube P b.top ((x:ℝ)+b.drift P v) := by
      funext i
      simp only [beta,ha,show (3:ℕ) ≠ 2 by decide,↓reduceIte,anchor,other,UpperSlope.lift,
        UpperSlope.cube]
      push_cast
      rw [add_right_comm]
    rw [hβ]
    apply UpperSlope.Nuisance.cubic _ _ (Nat.mul_pos h.dp h.wp) hd _ he
    rcases le_or_gt b.top (P^2) with l|l
    · exact Or.inr l
    · left
      simp [drift,l]

end Band

def blocks (l : Fin s → Band) (hl : ∀ u, (l u).Valid R P Q K S) (x v : ℤ) :
    UpperSlope.Blocks P Q K s x where
  W u := (l u).width
  β u := (l u).beta P x v
  block u := (l u).win P x v
  pos u := (hl u).wp
  width _ _ _ := rfl
  linear _ _ _ := rfl
  kind u j := Band.kind (hl u) x v j

end Niceness.Audit.Upper
