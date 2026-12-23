import CarryPhase

/-!
# Incrementing one vertex of the incoming carry

The output changes only on a single digit value. Away from that value
the two row integrands differ by exactly a signed discrete derivative.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {s b : ℕ} [NeZero b] {c d : State s} {A : Face s} {f : Fin b → ℂ} {v : State s → ℂ}

def Inc (c d : State s) (A : Face s) : Prop :=
  d A = c A + 1 ∧ ∀ B, B ≠ A → d B = c B

def ratio (f : Fin b → ℂ) (x : Fin b) := f (x+1) * conj (f x)

theorem ratio_norm (hf : UnitMask f) (x : Fin b) : ‖ratio f x‖ = 1 := by
  simp [ratio, hf x, hf (x+1)]

theorem ratio_mul (hf : UnitMask f) (x : Fin b) : ratio f x * f x = f (x+1) := by
  rw [ratio, mul_assoc, mul_comm (conj _), cancel (hf x), mul_one]

def last (b : ℕ) [NeZero b] : Fin b := ⟨b-1, by have := NeZero.pos b; omega⟩

theorem last_mass : 𝔼 x : Fin b, (if x = last b then (2:ℝ) else 0) = 2/b := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem next_inc (hd : Inc c d A) (w : Draw s b) (h : digit w c A ≠ last b) :
    next w d = next w c := by
  funext B
  by_cases he : B = A
  · subst B
    let z := raw w A + c A
    have hn : z % b + 1 < b := by
      have ht : z % b ≠ b-1 := fun he => h (Fin.ext he)
      have := Nat.mod_lt z (NeZero.pos b)
      omega
    rw [next, next, hd.1, ← Nat.add_assoc]
    change (z+1)/b = z/b
    conv_lhs => rw [← Nat.mod_add_div z b, add_right_comm, Nat.add_mul_div_left _ _ (NeZero.pos b),
      Nat.div_eq_of_lt hn, zero_add]
  · rw [next, next, hd.2 B he]

open Fin.NatCast in
theorem one_inc (hd : Inc c d A) (hf : UnitMask f) (w : Draw s b) :
    one f d w = signed A (ratio f (digit w c A)) * one f c w := by
  have h : digit w d A = digit w c A + 1 := by
    rw [digit, digit, hd.1, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
  rw [one, one, ← mul_prod_erase _ _ (mem_univ A), ← mul_prod_erase
    (univ : Finset (Face s)) (fun B => signed B (f (digit w c B))) (mem_univ A),
    ← mul_assoc, ← signed_mul, ratio_mul hf, h]
  congr 1
  exact prod_congr rfl fun B hB => by rw [digit, digit, hd.2 B (mem_erase.mp hB).1]

def part (f : Fin b → ℂ) (v : State s → ℂ) (c : State s) (w : Draw s b) :=
  one f c w * v (next w c)

theorem part_bound (hf : UnitMask f) (hv : Cap v) (hc : legal c) (w : Draw s b) :
    ‖part f v c w‖ ≤ 1 := by
  rw [part, norm_mul, one_norm hf, one_mul]
  exact hv _ (next_legal (NeZero.pos b) w hc)

theorem jump (hf : UnitMask f) (hv : Cap v) (hc : legal c) (hd : legal d) (hi : Inc c d A) :
    𝔼 w : Draw s b, ‖part f v d w - signed A (ratio f (digit w c A)) * part f v c w‖ ≤
      2/b := by
  rw [← last_mass, ← digit_uniform c A (fun x => if x = last b then (2:ℝ) else 0)]
  apply expect_le_expect
  intro w _
  split
  · apply (norm_sub_le _ _).trans
    rw [norm_mul, signed_norm, ratio_norm hf, one_mul]
    linarith [part_bound hf hv hd w, part_bound hf hv hc w]
  · rename_i he
    rw [part, part, next_inc hi w he, one_inc hi hf, mul_assoc, sub_self, norm_zero]

end Niceness.Audit.Carry
