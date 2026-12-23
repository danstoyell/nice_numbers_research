import UpperLayoutScale
import MiddleWord

/-! Locating a dense cubic block and transporting the packet hypothesis. -/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open AuxNiceness.C3.Cost.Carry (wordW)
open scoped Classical
variable {b L g t j s : ℕ}

def localIndex (s L g : ℕ) (i : Fin b) := i.val-(s+cubeStart L g)

theorem Scale.close (l : Scale (rootLen b) g t) (i : Fin b) (hi : Many.upper radius b s i) :
    s+cubeStart (rootLen b) g ≤ i.val ∧
    localIndex s (rootLen b) g i < cubeDigits (rootLen b) g ∧
    2*rootLen b ≤ i.val-s+1+t ∧ i.val-s+1 ≤ 2*rootLen b+t := by
  have hp : 0 < (rootLen b:ℝ) := by exact_mod_cast l.lp
  have hh := abs_le.mp hi.2
  let k := i.val-s
  have u := (div_le_iff₀ hp).mp (show ((k:ℝ)+1)/(rootLen b) ≤ 2+radius by
    unfold k;linarith [hh.2])
  have a := (le_div_iff₀ hp).mp (show 2-radius ≤ ((k:ℝ)+1)/(rootLen b) by
    unfold k;linarith [hh.1])
  have r : (rootLen b:ℝ) ≤ 400000000*t := by exact_mod_cast l.enough
  unfold radius at u a
  have h₁ : 2*rootLen b ≤ i.val-s+1+t := by
    exact_mod_cast (show 2*(rootLen b:ℝ) ≤ k+1+(t:ℝ) by linarith only [r,a,Nat.cast_nonneg (α:=ℝ) t])
  have h₂ : i.val-s+1 ≤ 2*rootLen b+t := by
    exact_mod_cast (show (k:ℝ)+1 ≤ 2*(rootLen b:ℝ)+t by linarith only [r,u,Nat.cast_nonneg (α:=ℝ) t])
  have := hi.1
  have := l.room
  have := l.grid
  have := l.gp
  unfold localIndex cubeStart cubeDigits
  omega

def localSet (s L g : ℕ) (C : Finset (Fin b)) := C.image (localIndex s L g)

theorem Scale.choose (l : Scale (rootLen b) g t) (C : Finset (Fin b))
    (hC : ∀ i ∈ C, Many.upper radius b s i) (cp : C.Nonempty) :
    ∃ j, Pick (rootLen b) g t j ∧
      C.card ≤ count * (insideAI (localSet s (rootLen b) g C) (cubeDigits (rootLen b) g) t j).card := by
  let I := localSet s (rootLen b) g C
  have sub : I ⊆ range (cubeDigits (rootLen b) g) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (l.close i (hC i hi)).2.1
  have size : I.card = C.card := by
    apply card_image_iff.mpr
    intro i hi k hk e
    have a := (l.close i (hC i hi)).1
    have c := (l.close k (hC k hk)).1
    apply Fin.ext
    unfold localIndex at e
    omega
  obtain ⟨j,hj,⟨k,hk⟩,c⟩ := chooseAI l.tp I sub (cp.image _)
  have z := l.bands
  rw [indices,card_disjSum] at z
  rw [size] at c
  refine ⟨j,⟨l,hj,?_,?_⟩,c.trans (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans z))⟩
  all_goals
    obtain ⟨ki,kk⟩ := mem_filter.mp hk
    obtain ⟨i,hi,e⟩ := mem_image.mp kk
    have := l.close i (hC i hi)
    rw [mem_range,lenAI] at ki
    unfold localIndex at e
    unfold top start digits lenAI
    omega

end Niceness.Audit.UpperLayout
