import CarryScale

/-!
# The exact phase twist which absorbs the outgoing carries

The axis pairing in `split_axis` and `cancel_phase` is adapted from
Niceness C3 Carries.lean, copyright (c) 2026 Dan Stoyell, MIT license
as reproduced in LICENSE-upstream.txt.
-/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real Joint
open scoped BigOperators ComplexConjugate
variable {b s : ℕ}

theorem split_axis (i : Fin s) (g : Finset (Fin s) → ℂ) :
    (∏ A : Finset (Fin s), g A) = ∏ A : Finset (Fin s), if i ∈ A then 1 else g A*g (insert i A) := by
  rw [← prod_filter_mul_prod_filter_not univ (fun A : Finset (Fin s) => i ∈ A) g,mul_comm,
    prod_ite,prod_const_one,one_mul,prod_mul_distrib]
  congr 1
  symm
  apply prod_bij (fun A _ => insert i A)
  · intro A _;simp
  · intro A ha B hb he
    simpa only [erase_insert (mem_filter.mp ha).2,erase_insert (mem_filter.mp hb).2]
      using congrArg (fun T : Finset (Fin s) => T.erase i) he
  · intro A ha
    exact ⟨A.erase i,by simp,insert_erase (mem_filter.mp ha).2⟩
  · intros;rfl

theorem cancel_phase {i j : Fin s} (hij : i ≠ j) (χ : ℕ → ℂ)
    (ha : ∀ x y, χ (x+y) = χ x*χ y)
    (hu : ∀ x, χ x*(starRingEnd ℂ) (χ x) = 1) (w : Draw s b) :
    ∏ A : Finset (Fin s), signed A (χ (raw w A)) = 1 := by
  have h (A : Finset (Fin s)) (hi : i ∉ A) :
      signed A (χ (raw w A)) * signed (insert i A) (χ (raw w (insert i A))) =
        if Even A.card then (starRingEnd ℂ) (χ (w.2 i).val) else χ (w.2 i).val := by
    have ht : raw w (insert i A) = raw w A + (w.2 i).val := by
      unfold raw;rw [sum_insert hi,add_comm (w.2 i).val,add_assoc]
    rw [ht,ha]
    unfold signed
    simp only [card_insert_of_notMem hi,Nat.even_add_one]
    by_cases he : Even A.card
    · simp only [he,↓reduceIte,not_true_eq_false,map_mul,← mul_assoc,hu,one_mul]
    · simp only [he,↓reduceIte,not_false_eq_true]
      rw [← mul_assoc,mul_comm ((starRingEnd ℂ) _),hu,one_mul]
  rw [split_axis i,split_axis j]
  apply prod_eq_one
  intro A _
  by_cases hj : j ∈ A
  · simp [hj]
  by_cases hi : i ∈ A
  · simp [hi]
  have hk : i ∉ insert j A := by simp [hij,hi]
  rw [ite_eq_right hj,ite_eq_right hi,ite_eq_right hk,h A hi,h _ hk,card_insert_of_notMem hj]
  by_cases he : Even A.card <;> simp [Nat.even_add_one,he,hu,mul_comm ((starRingEnd ℂ) _)]

theorem raw_cancel (hs : 2 ≤ s) (β : ℝ) (w : Draw s b) :
    ∏ A : Face s, signed A (wave (β*raw w A)) = 1 := by
  apply cancel_phase (i := (⟨0,by omega⟩ : Fin s)) (j := ⟨1,by omega⟩) (χ := fun n => wave (β*n))
  · exact fun h => by have := congrArg Fin.val h; simp at this
  · intro x y
    rw [Nat.cast_add, mul_add, wave_add]
  · intro x
    exact cancel (wave_norm _)

def twist (β : ℝ) (f : Fin b → ℂ) : Fin b → ℂ := fun i => f i * wave (β*i.val)

theorem twist_unit {f : Fin b → ℂ} (hf : UnitMask f) (β : ℝ) : UnitMask (twist β f) := by
  intro x
  rw [twist, norm_mul, hf, wave_norm, one_mul]

variable [NeZero b] {μ : ℂ} {β : ℝ}

theorem phase_root (hμ : ‖μ‖ = 1) : ∃ β : ℝ, wave (-(β*b)) = μ := by
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  refine ⟨-μ.arg/(2*π)/b,?_⟩
  rw [div_mul_cancel₀ _ hb.ne', wave, neg_div, neg_neg, mul_div_cancel₀ _ (by positivity)]
  simpa only [hμ, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I μ

theorem wave_pow (x : ℝ) (n : ℕ) : wave (x*n) = wave x ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem twist_one (hs : 2 ≤ s) (f : Fin b → ℂ) (h : wave (-(β*b)) = μ)
    (w : Draw s b) :
    one (twist β f) 0 w = one f 0 w * scale μ (next w 0) := by
  have he (A : Face s) : wave (β * (digit w 0 A).val) =
      μ ^ next w 0 A * wave (β * raw w A) := by
    have hval : (digit w 0 A).val + b * next w 0 A = raw w A := by
      change (raw w A + 0)%b + b*((raw w A + 0)/b) = _
      simpa using Nat.mod_add_div (raw w A) b
    have hval' : ((digit w 0 A).val:ℝ) + b * (next w 0 A:ℝ) = raw w A := by exact_mod_cast hval
    rw [← h, ← wave_pow, ← wave_add, ← hval']
    congr 1
    ring
  simp only [one, twist, scale, he, signed_mul, prod_mul_distrib, raw_cancel hs, mul_one]

open Fin.NatCast in
theorem one_zero (f : Fin b → ℂ) (x : Fin b) (h : Fin s → Fin b) :
    one f 0 (x,h) = ∏ A : Face s, Dual.vertex f x h A := by
  unfold one
  apply prod_congr rfl
  intro A _
  simp only [digit_eq, Pi.zero_apply, Nat.cast_zero, add_zero]
  rfl

end Niceness.Audit.Carry
