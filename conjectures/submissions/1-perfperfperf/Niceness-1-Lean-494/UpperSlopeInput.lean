import UpperTarget
import UpperRetained
import UpperSlopePair
import UpperSlopePowers

/-!
# The slopes, intercepts and exceptional set used at a retained cell

Index nuisances across all four copies by Fin s. Only the slopes and
widths are restricted. Offsets and factors are arbitrary.
-/
namespace Niceness.Audit.UpperSlope
open Finset Upper AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {X : ℝ} {R P Q K s T : ℕ} {x m d : ℤ}

structure Blocks (P Q K s : ℕ) (x : ℤ) where
  W : Fin s → ℕ
  β : Fin s → ℕ → ℕ → ℝ
  block : Fin s → ℕ → ℕ → WindowAD
  pos : ∀ u, 0 < W u
  width : ∀ u i j, (block u i j).width = W u
  linear : ∀ u i j, (block u i j).slope = W u * β u i j
  kind : ∀ u j, Nuisance P Q K (W u) x (fun i => β u i j)

def lift (P : ℕ) (x : ℤ) (i : ℕ) : ℤ := x+P*i

theorem lift_slope (P Q : ℕ) (x : ℤ) (i : ℕ) :
    (Upper.slope (lift P x i) : ℝ)/Q = cube P Q x i := by
  unfold Upper.slope lift cube
  push_cast
  rfl

def Blocks.family (z : Blocks P Q K s x) (X : ℝ) (R : ℕ) (m d : ℤ) (j : ℕ) : Family where
  windows := fun i => List.ofFn fun u => z.block u i j
  X := fun i => Upper.slope (lift P x i)
  Y := fun _ => Upper.slope (lift P x j)
  p := Upper.first P Q K x
  q := Upper.second R P Q K m d x
  r := fun _ => Upper.first P Q K x j
  t := fun _ => Upper.second R P Q K m d x j
  bad := (range (R^20)).filter fun i =>
    ¬Good X K univ z.W (cube P Q x i) (cube P Q x j) (fun u => z.β u i j)

theorem Blocks.good (z : Blocks P Q K s x) {i j : ℕ} (hi : i < R^20)
    (ok : i ∉ (z.family X R m d j).bad) :
    Good X K univ z.W (cube P Q x i) (cube P Q x j) (fun u => z.β u i j) := by
  by_contra ne
  apply ok
  exact mem_filter.mpr ⟨mem_range.mpr hi,ne⟩

theorem Blocks.bad (z : Blocks P Q K s x) (m d : ℤ) (w : Window X P Q (R^20)) :
    (∑ j ∈ range (R^20), ((z.family X R m d j).bad.card:ℝ)) ≤
      (s+2:ℝ)*9*((R^20:ℕ):ℝ)^2/X^2 := by
  have h := sum_bad w x univ z.β z.W (fun u _ j _ => z.kind u j)
  rw [sum_comm,card_univ,Fintype.card_fin] at h
  apply le_trans _ h
  apply sum_le_sum
  intro j _
  simp only [family,← sum_boole,ite_not,le_refl]

end
end Niceness.Audit.UpperSlope
