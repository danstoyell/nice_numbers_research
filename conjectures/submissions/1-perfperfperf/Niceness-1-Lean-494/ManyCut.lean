import ManyScalar

/-! # A finite nonnegative partition for rational fractional parts

Compare the bins of y and y+x with a uniform random grid point y.
Coincidence of the two bins is the sole exceptional event.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset
open scoped BigOperators

variable {M a : ℕ} [NeZero M] [NeZero a]

def grid (x : Fin M) : ℝ := x.val / (M:ℝ)

theorem grid_bounds (x : Fin M) : 0 ≤ grid x ∧ grid x < 1 :=
  ⟨by unfold grid; positivity,(div_lt_one (Nat.cast_pos.mpr (NeZero.pos M) : 0 < (M:ℝ))).mpr (by exact_mod_cast x.isLt)⟩

theorem grid_add (x y : Fin M) :
    grid (y+x) - grid y = grid x ∨ grid (y+x) - grid y = grid x - 1 := by
  unfold grid
  rw [Fin.val_add_eq_ite]
  split
  · rename_i h
    right
    rw [Nat.cast_sub h,Nat.cast_add]
    have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
    field_simp
    ring
  · left
    rw [Nat.cast_add]
    ring

def bin (a : ℕ) [NeZero a] (x : Fin M) : Fin a :=
  ⟨⌊grid x*a⌋₊, Nat.floor_lt (by have := (grid_bounds x).1; positivity) |>.mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr (NeZero.pos a)) (grid_bounds x).2)⟩

theorem bin_bounds (x : Fin M) :
    grid (bin a x) ≤ grid x ∧ grid x < grid (bin a x) + 1/a := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast NeZero.pos a
  have hx := (grid_bounds x).1
  change (⌊grid x*a⌋₊:ℝ) / a ≤ grid x ∧ grid x < (⌊grid x*a⌋₊:ℝ) / a + 1/a
  rw [div_le_iff₀ ha,←add_div,lt_div_iff₀ ha]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

def gate (i : Fin a × Fin a) (x : Fin M) : ℝ :=
  𝔼 y : Fin M, if (bin a (y+x),bin a y) = i then (1:ℝ) else 0

theorem gate_nonneg (i : Fin a × Fin a) (x : Fin M) : 0 ≤ gate i x :=
  expect_nonneg fun _ _ => by split <;> simp

theorem gate_mass (a : ℕ) [NeZero a] (x : Fin M) :
    (∑ i : Fin a × Fin a, gate i x) = 1 := by
  unfold gate
  rw [←expect_sum_comm]
  simp

theorem gate_point {i : Fin a × Fin a} {x : Fin M} (h : gate i x ≠ 0) :
    ∃ y, (bin a (y+x),bin a y) = i := by
  by_contra! hn
  exact h (by simp [gate,hn])

def start (i : Fin a × Fin a) :=
  grid i.1 - grid i.2 - 1/a + if i.1 < i.2 then (1:ℝ) else 0

theorem gate_good {i : Fin a × Fin a} {x : Fin M} (h : gate i x ≠ 0)
    (hi : i.1 ≠ i.2) : grid x ∈ Set.Icc (start i) (start i + 2/a) := by
  obtain ⟨y,rfl⟩ := gate_point h
  obtain ⟨h1,h2⟩ := bin_bounds (a := a) (y+x)
  obtain ⟨h3,h4⟩ := bin_bounds (a := a) y
  obtain ⟨hx,hx'⟩ := grid_bounds x
  simp only [start,Set.mem_Icc] at *
  rcases lt_or_gt_of_ne hi with hlt|hgt
  · have le : grid (bin a (y+x)) + 1/a ≤ grid (bin a y) := by
      unfold grid
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
    rw [ite_eq_left hlt]
    rcases grid_add x y with he|he <;> constructor <;> linarith [show (2:ℝ)/a = 1/a + 1/a by ring]
  · have le : grid (bin a y) + 1/a ≤ grid (bin a (y+x)) := by
      rw [grid,grid,←add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity)
    rw [ite_eq_right (not_lt_of_ge hgt.le)]
    rcases grid_add x y with he|he <;> constructor <;> linarith [show (2:ℝ)/a = 1/a + 1/a by ring]

theorem gate_bad {i : Fin a × Fin a} {x : Fin M} (h : gate i x ≠ 0)
    (hi : i.1 = i.2) : grid x < 1/a ∨ 1 - 1/a < grid x := by
  obtain ⟨y,rfl⟩ := gate_point h
  obtain ⟨h1,h2⟩ := bin_bounds (a := a) (y+x)
  obtain ⟨h3,h4⟩ := bin_bounds (a := a) y
  change bin a (y+x) = bin a y at hi
  rw [hi] at h1 h2
  rcases grid_add x y with he|he
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end Niceness.Audit.Many
