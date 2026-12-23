import ManyAddresses

/-! # Return to the root sum before charging the number of retained cutoffs -/
noncomputable section
namespace Niceness.Audit.Many
open Niceness.Audit.Circle Finset Real
open scoped Classical
local instance (priority := high) (b : ℕ) : DecidableEq (Fin b) := Classical.typeDecidableEq _

variable {b a s M H : ℕ} [NeZero M] [NeZero a] {f : Family b} {η B : ℝ}
    {u : Fin b → ℤ → Fin M}

def weighted (s : ℕ) (f : Family b) (W : ℤ → ℂ) : ℂ :=
  ∑ n ∈ band b s, W n * Contour.wordProduct f (sample b (word b 2 3 n))

def perChoice (s : ℕ) (f : Family b) (u : Fin b → ℤ → Fin M) (j : Choices (Fin b) a) :=
  weighted s f (fun z => (piece u j z:ℂ))

theorem partition_band (a : ℕ) [NeZero a] (s : ℕ) (f : Family b) (u : Fin b → ℤ → Fin M) :
    bandSum b s f = ∑ j : Choices (Fin b) a, perChoice s f u j := by
  unfold perChoice weighted
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  erw [←sum_mul,←Complex.ofReal_sum,piece_mass a u n,Complex.ofReal_one,one_mul]

theorem per_choice_norm (hf : ∀ i, Contour.Bounded (f i)) (s : ℕ) (u : Fin b → ℤ → Fin M)
    (j : Choices (Fin b) a) : ‖perChoice s f u j‖ ≤ ∑ n ∈ A b, piece u j (n:ℤ) := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show band b s ⊆ A b from filter_subset _ _)
    (fun _ _ _ => piece_pos _ _ _))
  unfold perChoice weighted
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (piece_pos _ _ _)]
  apply mul_le_of_le_one_right (piece_pos _ _ _)
  rw [Contour.wordProduct,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _ _)

theorem retained_count (a b : ℕ) (J : Finset (Choices (Fin b) a)) :
    (J.card:ℝ) ≤ exp ((a:ℝ)^2*b) := by
  have hh := card_le_univ J
  simp only [Choices,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at hh
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_pow,Nat.cast_mul,mul_comm _ (b:ℝ),exp_nat_mul,sq]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((a:ℝ)*a)]) _

set_option maxHeartbeats 600000 in
theorem retain_band (hb : 2 ≤ b) (hf : b ∈ powTwoFamily) (hs : (band b s).Nonempty)
    (hH : 0 < H) (ha : 16*H ≤ a) (hc : ∀ i, Contour.Bounded (f i))
    (hu : ∀ i (z : ℤ), Int.fract ((argument b s 0 1 i).eval (z:ℝ)) = grid (u i z))
    (hbad : ((crowded b H η).card:ℝ) ≤ exp (-(B+1)*b) * (A b).card)
    (hgood : ∀ j : Choices (Fin b) a, (exceptions j).card < ⌈η*b⌉₊ →
      ‖perChoice s f u j‖ ≤ exp (-(B+1+(a:ℝ)^2)*b) * (A b).card) :
    Bound B s f := by
  let J := (univ : Finset (Choices (Fin b) a))
  let P := fun j : Choices (Fin b) a => ⌈η*b⌉₊ ≤ (exceptions j).card
  let R := exp (-(B+1)*b) * (A b).card
  have h₁ : (∑ j ∈ J.filter P, ‖perChoice s f u j‖) ≤ R := by
    apply le_trans (sum_le_sum (fun j _ => per_choice_norm hc s u j))
    rw [sum_comm]
    exact (discard_sieve hb hH ha (place_lt hf hs) (address_inj s) (exponent_cases s) hu η).trans hbad
  have h₂ : (∑ j ∈ J.filter (fun j => ¬ P j), ‖perChoice s f u j‖) ≤ R := by
    apply le_trans (sum_le_sum (fun j hj => hgood j (lt_of_not_ge (mem_filter.mp hj).2)))
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (retained_count _ _ _) (by positivity)).trans_eq
    rw [←mul_assoc,←exp_add,show (a:ℝ)^2*b+-(B+1+(a:ℝ)^2)*b = -(B+1)*b by ring]
  unfold Bound
  rw [partition_band a _ _ u]
  apply (norm_sum_le _ _).trans
  rw [←sum_filter_add_sum_filter_not J P]
  apply (add_le_add h₁ h₂).trans
  unfold R
  rw [←two_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 2 ≤ exp (b:ℝ) := by
    linarith [add_one_le_exp (b:ℝ),show (2:ℝ) ≤ b by exact_mod_cast hb]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
  rw [←exp_add,show (b:ℝ)+-(B+1)*b = -B*b by ring]

end Niceness.Audit.Many
