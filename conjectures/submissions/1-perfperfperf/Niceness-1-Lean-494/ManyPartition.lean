import ManyGrid
import ManyScalarProduct

/-! # The scalar partition for a complete list of polynomial inputs

The partition is nonnegative and sums to one at the original point.
Discarding all choices with many exceptions therefore costs only the
mass of points with many inputs near an integer.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset FloorRow
open scoped Classical

variable {X : Type} [Fintype X] {M a : ℕ} [NeZero M] [NeZero a]

abbrev Choices (X : Type) (a : ℕ) := X → Fin a × Fin a

def piece (x : X → ℤ → Fin M) (j : Choices X a) (z : ℤ) : ℝ :=
  ∏ i, gate (j i) (x i z)

def exceptions (j : Choices X a) : Finset X := univ.filter fun i => (j i).1 = (j i).2

def edge (a : ℕ) (P : X → Polynomial ℝ) (z : ℤ) : Finset X :=
  univ.filter fun i => Int.fract ((P i).eval (z:ℝ)) < 1/a ∨
    1 - 1/a < Int.fract ((P i).eval (z:ℝ))

theorem piece_pos (x : X → ℤ → Fin M) (j : Choices X a) (z : ℤ) :
    0 ≤ piece x j z := prod_nonneg fun _ _ => gate_nonneg _ _

theorem piece_mass (a : ℕ) [NeZero a] (x : X → ℤ → Fin M) (z : ℤ) :
    ∑ j : Choices X a, piece x j z = 1 := by
  have eq : (∏ i, ∑ k : Fin a × Fin a, gate k (x i z)) = 1 := by simp [gate_mass]
  rw [Fintype.prod_sum] at eq
  exact eq

theorem piece_cap (x : X → ℤ → Fin M) (j : Choices X a) (z : ℤ) :
    piece x j z ≤ 1 :=
  (single_le_sum (s := univ) (f := fun i => piece x i z)
    (fun _ _ => piece_pos _ _ _) (mem_univ j)).trans_eq (piece_mass _ _ _)

variable {P : X → Polynomial ℝ} {x : X → ℤ → Fin M}

theorem piece_scalar (hp : ∀ i, (P i).natDegree ≤ 3)
    (hx : ∀ i (z : ℤ), Int.fract ((P i).eval (z:ℝ)) = grid (x i z)) (j : Choices X a) :
    Scalar 1 (fun z => (piece x j z:ℂ)) := by
  simp only [piece,Complex.ofReal_prod]
  exact scalar_product (fun i => gate_scalar (hp i) (hx i) (j i))

theorem piece_support {j : Choices X a} {z : ℤ} (h : piece x j z ≠ 0) (i : X) :
    gate (j i) (x i z) ≠ 0 := fun hi => h (prod_eq_zero (mem_univ i) hi)

theorem piece_window {Y : Type} {δ : ℝ} (ha : 2/(a:ℝ) ≤ δ)
    (hx : ∀ i (z : ℤ), Int.fract ((P i).eval (z:ℝ)) = grid (x i z)) (j : Choices X a)
    (ι : Y → X) (hι : ∀ y, ι y ∉ exceptions j) :
    Window (fun y => P (ι y)) (Function.support (piece x j)) δ := by
  intro y
  refine ⟨start (j (ι y)),?_⟩
  intro z hz
  rw [hx]
  have hi : (j (ι y)).1 ≠ (j (ι y)).2 := fun he =>
    hι y (mem_filter.mpr ⟨mem_univ _,he⟩)
  obtain ⟨h₁,h₂⟩ := gate_good (piece_support hz (ι y)) hi
  exact ⟨h₁,h₂.trans (add_le_add_right ha _)⟩

theorem piece_bad (hx : ∀ i (z : ℤ), Int.fract ((P i).eval (z:ℝ)) = grid (x i z))
    {j : Choices X a} {z : ℤ} (h : piece x j z ≠ 0) :
    exceptions j ⊆ edge a P z := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [hx]
  exact gate_bad (piece_support h i) (mem_filter.mp hi).2

theorem discard (a K : ℕ) [NeZero a]
    (hx : ∀ i (z : ℤ), Int.fract ((P i).eval (z:ℝ)) = grid (x i z)) (z : ℤ) :
    (∑ j ∈ (univ : Finset (Choices X a)).filter (fun j => K ≤ (exceptions j).card), piece x j z) ≤
      if K ≤ (edge a P z).card then 1 else 0 := by
  split
  · apply le_trans _ (piece_mass a x z).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => piece_pos _ _ _)
  · rename_i hk
    apply le_of_eq
    apply sum_eq_zero
    intro j hj
    by_contra h
    exact hk ((mem_filter.mp hj).2.trans (card_le_card (piece_bad hx h)))

end Niceness.Audit.Many
