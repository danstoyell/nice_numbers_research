import CarryGrid

/-! # The probability of a cell crossing any carry boundary -/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s b D : ℕ}

def edge (D : ℕ) (x : Fin b) : ℝ := if Safe D x then 0 else 2

theorem edge_nonneg (D : ℕ) (x : Fin b) : 0 ≤ edge D x := by
  unfold edge
  split <;> norm_num

theorem edge_sum (D b : ℕ) : ∑ x : Fin b, edge D x ≤ 4*D := by
  let a := fun x : Fin b => x.val
  let z := fun x : Fin b => b-1-x.val
  have low (v : Fin b → ℕ) (hv : Function.Injective v) :
      ∑ x : Fin b, (if v x < D then (2:ℝ) else 0) ≤ 2*D := by
    have h : (univ.filter (fun x => v x < D)).card ≤ D := by
      simpa only [card_range] using card_le_card_of_injOn v
        (show Set.MapsTo v ↑(univ.filter (fun x => v x < D)) ↑(range D) from
          fun x hx => mem_range.mpr (mem_filter.mp hx).2) hv.injOn
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)
  have ha := low a (fun _ _ h => Fin.ext h)
  have hz := low z (by intro x y h; unfold z at h; apply Fin.ext; omega)
  have he : ∀ x : Fin b, edge D x ≤
      (if a x < D then (2:ℝ) else 0) + (if z x < D then (2:ℝ) else 0) := by
    intro x
    unfold edge Safe a z
    split_ifs <;> norm_num
    omega
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [sum_add_distrib]
  linarith

variable [NeZero b]

theorem edge_avg (D b : ℕ) [NeZero b] : 𝔼 x : Fin b, edge D x ≤ 4*D/b := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (edge_sum D b) (by positivity)

theorem uniform_inc (i : Fin s) (f : Fin b → ℝ) :
    𝔼 w : Draw s b, f (w.2 i) = 𝔼 x, f x := by
  rw [← univ_product_univ,expect_product]
  change (𝔼 _x : Fin b, 𝔼 h : Fin s → Fin b, f (h i)) = _
  rw [Fintype.expect_const]
  simpa only [Circle.loc,sum_singleton,zero_add] using
    Circle.loc_uniform (0 : Fin b) (singleton_nonempty i) f

def borders (J : ℕ) (c : State s) (w : Draw s b) :=
  (∑ i : Fin s, edge (2 * mesh b J) (w.2 i)) +
    ∑ A : Face s, edge (radius s b J) (digit w c A)

theorem borders_avg (J : ℕ) (c : State s) :
    𝔼 w : Draw s b, borders J c w ≤
      s * (4 * (2 * (mesh b J:ℝ))/b) + (2:ℝ)^s * (4 * radius s b J/b) := by
  unfold borders
  rw [expect_add_distrib,expect_sum_comm,expect_sum_comm]
  simp only [uniform_inc,digit_uniform,sum_const,card_univ,Fintype.card_fin,
    Face,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h1 := edge_avg (2*mesh b J) b
  push_cast at h1
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left (edge_avg _ _) (by positivity))

end Niceness.Audit.Carry
