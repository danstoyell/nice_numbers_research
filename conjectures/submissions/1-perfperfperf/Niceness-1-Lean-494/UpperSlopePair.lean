import UpperSlopeFamily

/-! Simultaneous good tests for the two lifts and all nuisance factors. -/
namespace Niceness.Audit.UpperSlope
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} {X : ℝ} {P Q K T : ℕ}

def Good (X : ℝ) (K : ℕ) (I : Finset ι) (W : ι → ℕ)
    (α γ : ℝ) (β : ι → ℝ) : Prop :=
  Plain X α γ ∧ Plain X γ α ∧ ∀ u ∈ I, Regular X K (W u) α (β u)

theorem sum_bad (w : Window X P Q T) (x : ℝ) (I : Finset ι)
    (β : ι → ℕ → ℕ → ℝ) (W : ι → ℕ)
    (hβ : ∀ u ∈ I, ∀ j ∈ range T, Nuisance P Q K (W u) x (fun i => β u i j)) :
    (∑ i ∈ range T, ∑ j ∈ range T,
      if Good X K I W (cube P Q x i) (cube P Q x j) (fun u => β u i j)
      then (0:ℝ) else 1) ≤ (I.card+2:ℝ)*9*T^2/X^2 := by
  let A := cube P Q x
  let D := fun i j => if ¬ Plain X (A i) (A j) then (1:ℝ) else 0
  let B := fun i j => if ∃ u ∈ I, ¬Regular X K (W u) (A i) (β u i j) then (1:ℝ) else 0
  have du : (∑ i ∈ range T, ∑ j ∈ range T, D i j) ≤ T*(9*T/X^2) := by
    rw [sum_comm,← nsmul_eq_mul,← card_range T,← sum_const,card_range]
    apply sum_le_sum
    intro j _
    unfold D
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact plain_bound w x (A j)
  have bu : (∑ i ∈ range T, ∑ j ∈ range T, B i j) ≤ T*(I.card*(9*T/X^2)) := by
    rw [sum_comm,← nsmul_eq_mul,← card_range T,← sum_const,card_range]
    apply sum_le_sum
    intro j hj
    unfold B
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact family_bound w I (fun u i => β u i j) W (fun u hu => hβ u hu j hj)
  apply le_trans (b:=∑ i ∈ range T, ∑ j ∈ range T, (D i j + D j i + B i j))
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    change (if Good X K I W (A i) (A j) _ then (0:ℝ) else 1) ≤ _
    unfold D B Good
    split_ifs <;> norm_num
    rename_i hh h₁ h₂ h₃
    exact hh ⟨h₁,h₂,fun u hu => Classical.byContradiction (fun r => h₃ ⟨u,hu,r⟩)⟩
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => D j i)]
  exact (add_le_add (add_le_add du du) bu).trans_eq (by ring)

theorem sum_weighted_bad {σ : Type} (w : Window X P Q T)
    (I : Finset ι) (W : ι → ℕ) (V : Finset σ) (x ω : σ → ℝ)
    (hw : ∀ i ∈ V, 0 ≤ ω i) (β : σ → ι → ℕ → ℕ → ℝ)
    (hβ : ∀ z ∈ V, ∀ u ∈ I, ∀ j ∈ range T, Nuisance P Q K (W u) (x z) (fun i => β z u i j)) :
    (∑ z ∈ V, ω z * (∑ i ∈ range T, ∑ j ∈ range T,
      if Good X K I W (cube P Q (x z) i) (cube P Q (x z) j) (fun u => β z u i j)
      then (0:ℝ) else 1)) ≤ (∑ z ∈ V, ω z)*((I.card+2:ℝ)*9*T^2/X^2) := by
  rw [sum_mul]
  exact sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left
    (sum_bad w (x z) I (β z) W (hβ z hz)) (hw z hz))

end
end Niceness.Audit.UpperSlope
