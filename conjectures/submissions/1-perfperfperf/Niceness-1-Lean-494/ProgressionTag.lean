import ProgressionGrid

/-! # Uniform distribution of the labels of the selected shifts -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped BigOperators Classical

variable {K L : ℕ} [NeZero K] {τ : ℝ} {f : ℕ × ℕ → ℤ} {g : ℤ → ZMod K}

theorem tag_ave (tp : 0 < τ) (tu : τ ≤ 1)
    (h : ∀ u ∈ grid K L τ, g (f u) = u.1) (k : ZMod K) :
    (𝔼 u ∈ grid K L τ, if g (f u) = k then (1:ℝ) else 0) ≤ 1 / (side K τ : ℝ) := by
  have he : (𝔼 u ∈ grid K L τ, if g (f u) = k then (1:ℝ) else 0) =
      𝔼 u ∈ grid K L τ, if u.1 = k.val then (1:ℝ) else 0 := by
    apply expect_congr rfl
    intro u hu
    have hl := side_lt tp tu (NeZero.pos K) (mem_product.mp hu).1
    simp only [h u hu,← (ZMod.val_injective K).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt hl]
  rw [he,grid,expect_product]
  have hconst (i : ℕ) :
      (𝔼 _ ∈ range (side L τ), if i = k.val then (1:ℝ) else 0) =
      if i = k.val then 1 else 0 := Finset.expect_const (nonempty_side L τ) _
  change (𝔼 i ∈ range (side K τ), 𝔼 _ ∈ range (side L τ), if i = k.val then (1:ℝ) else 0) ≤ _
  simp_rw [hconst]
  simp only [expect_eq_sum_div_card,
    sum_ite_eq',card_range]
  split <;> simp

def link (tp : 0 < τ) (tu : τ ≤ 1)
    (h : ∀ u ∈ grid K L τ, g (f u) = u.1) : LinkAE (ZMod K) where
  p := law (nonempty K L τ) f
  label := g
  D := 64/τ
  pos := by positivity
  mass := by
    intro k
    have ha := integrate (nonempty K L τ) f (fun x => if g x = k then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at ha
    apply le_trans (b:=𝔼 i ∈ grid K L τ, if g (f i) = k then (1:ℝ) else 0)
    · rw [←ha]
      exact le_of_eq (sum_congr rfl (fun x _ => by by_cases h : g x = k <;> simp [h]))
    rw [ZMod.card,div_div]
    apply (tag_ave tp tu h k).trans
    have sp := side_pos K τ
    have kp := NeZero.pos K
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [side_lower K τ]

end Niceness.Audit.Progression
