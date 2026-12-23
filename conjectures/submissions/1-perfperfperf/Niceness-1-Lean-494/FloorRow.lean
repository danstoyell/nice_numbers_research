import Removal

/-!
# Removing a row of floor-polynomial inputs

The auxiliary group is a finite product of digit groups. Coefficients live
in the real sup-norm space on the same coordinate set. The bound counts
distinct coefficient triples, independently of the number of coordinates
and the number of repeated tests.
-/

noncomputable section
namespace Niceness.Audit.FloorRow

open Finset
open scoped BigOperators

variable {X : Type*}

/-- The integer lattice in the real vector space. -/
def ι : (X → ℤ) →+ (X → ℝ) where
  toFun w x := (w x : ℝ)
  map_zero' := by ext; simp
  map_add' w w' := by ext; simp

/-- Coordinatewise reduction to the digit group. -/
def π (b : ℕ) : (X → ℤ) →+ (X → ZMod b) where
  toFun w x := (w x : ZMod b)
  map_zero' := by ext; simp
  map_add' w w' := by ext; simp

theorem lattice [Fintype X] (w : X → ℤ) (hw : ‖ι w‖ < 1) : w = 0 := by
  funext i
  have h : |(w i : ℝ)| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (ι w) i).trans_lt hw
  have h' : -1 < w i ∧ w i < 1 := by exact_mod_cast abs_lt.mp h
  change w i = 0
  omega

def triple (P : X → Polynomial ℝ) : Pivot.Triple (X → ℝ) :=
  (fun i => (P i).coeff 3, fun i => (P i).coeff 2, fun i => (P i).coeff 1)

def floors (P : X → Polynomial ℝ) (z : ℤ) (i : X) : ℤ := ⌊(P i).eval (z : ℝ)⌋

def digits (b : ℕ) (P : X → Polynomial ℝ) (z : ℤ) : X → ZMod b :=
  π b (floors P z)

theorem digits_apply (b : ℕ) (P : X → Polynomial ℝ) (z : ℤ) (i : X) :
    digits b P z i = (⌊(P i).eval (z : ℝ)⌋ : ZMod b) := rfl

/-- The fractional parts stay in a real interval per coordinate.
The interval is allowed to vary with the coordinate. -/
def Window (P : X → Polynomial ℝ) (S : Set ℤ) (δ : ℝ) : Prop :=
  ∀ i, ∃ u : ℝ, ∀ z ∈ S, Int.fract ((P i).eval (z : ℝ)) ∈ Set.Icc u (u + δ)

theorem polynomial_eval (P : X → Polynomial ℝ) (hp : ∀ i, (P i).natDegree ≤ 3)
    (i : X) (z : ℤ) :
    (P i).eval (z : ℝ) = Pivot.eval (triple P) z i + (P i).coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show (P i).natDegree < 4 by have := hp i; omega)]
  simp [Finset.sum_range_succ, Pivot.eval, triple, zsmul_eq_mul]
  ring

variable {S : Set ℤ} {δ : ℝ}

/-- The constant coefficient cancels in differences. All remaining error
is the change of the fractional part, controlled by the cutoff. -/
theorem fits_floors [Fintype X] (P : X → Polynomial ℝ)
    (hp : ∀ i, (P i).natDegree ≤ 3) (hd : 0 ≤ δ) (hw : Window P S δ) :
    Row.Fits ι S δ (triple P) (floors P) := by
  intro z hz t ht
  apply (pi_norm_le_iff_of_nonneg hd).mpr
  intro i
  change ‖((floors P z i - floors P t i : ℤ) : ℝ) -
    (Pivot.eval (triple P) z i - Pivot.eval (triple P) t i)‖ ≤ δ
  rw [Real.norm_eq_abs, Int.cast_sub]
  have he : (floors P z i : ℝ) - floors P t i -
      (Pivot.eval (triple P) z i - Pivot.eval (triple P) t i) =
      Int.fract ((P i).eval (t : ℝ)) - Int.fract ((P i).eval (z : ℝ)) := by
    unfold floors
    linarith only [Int.floor_add_fract ((P i).eval (z : ℝ)),
      Int.floor_add_fract ((P i).eval (t : ℝ)), polynomial_eval P hp i z,
      polynomial_eval P hp i t]
  rw [he]
  obtain ⟨u, hu⟩ := hw i
  obtain ⟨ha, hb⟩ := hu z hz
  obtain ⟨hc, he'⟩ := hu t ht
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Niceness.Audit.FloorRow
