import IntegralExtract

/-!
# Coefficient estimate for finite polynomials

All sums use counting measure. R bounds the mean square, not its square
root. Only the radius and the additive slack are chosen before R. A family
meeting the size condition may include vectors with unbounded coordinates.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real

variable {α τ : Type*}

structure Family (U : Finset (α → ℂ)) (s : Finset α) (R : ℝ) : Prop where
  zero : 0 ∈ U
  first : ∀ u ∈ U, ∑ i ∈ s, ‖u i‖ ≤ s.card
  second : ∀ u ∈ U, ∑ i ∈ s, ‖u i‖ ^ 2 ≤ R * s.card

def exceptional (s : Finset α) (ν : α → ℕ) : ℕ :=
  (s.filter fun i => ν i ≠ 1).card

theorem charge_sum {K : ℝ} (hK : 1 ≤ K) (l : ℝ) (s : Finset α) (ν : α → ℕ) :
    ∑ i ∈ s, charge K l (ν i) ≤
      (K⁻¹-1)*s.card + (1+1/l) * exceptional s ν := by
  rw [← sum_filter_add_sum_filter_not s (fun i => ν i = 1)]
  have h1 : ∑ i ∈ s with ν i = 1, charge K l (ν i) =
      (singletons s ν : ℝ) * (K⁻¹-1) := by
    rw [singletons, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2
  have h2 : ∑ i ∈ s with ν i ≠ 1, charge K l (ν i) =
      (exceptional s ν : ℝ) * (1/l) := by
    rw [exceptional, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => ite_eq_right (mem_filter.mp hi).2
  have heq : (singletons s ν : ℝ) + exceptional s ν = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (fun i => ν i = 1) (s := s)
  rw [h1, h2, ← heq]
  linarith [show 0 ≤ K⁻¹ * (exceptional s ν : ℝ) by positivity]

variable {U : Finset (α → ℂ)} {s : Finset α} {K l R r ε A B : ℝ}

theorem energy_nonneg (hl : 0 < l) (hf : Family U s R) (z : α → ℂ) :
    0 ≤ energy U K l s z := by
  apply le_trans _ (potential_ge hl _ hf.zero)
  simp [price, gain]

theorem energy_ge (hl : 0 < l) (hf : Family U s R) (z : α → ℂ)
    {H : ℝ} {u : α → ℂ} (hu : u ∈ U)
    (corr : s.card * H ≤ ∑ i ∈ s, (z i * u i).re) :
    s.card * (H-1) - 2*l*(K+1)^2*R*s.card ≤ energy U K l s z := by
  apply le_trans _ (potential_ge hl _ hu)
  rw [le_div_iff₀ hl]
  simp only [price, gain, sum_sub_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub corr (hf.first u hu)) hl.le,
    mul_le_mul_of_nonneg_left (hf.second u hu) (sq_nonneg (l*(K+1)))]

theorem polynomial_energy (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : Family U s R)
    (z : α → ℂ) {H : ℝ} (hHr : 0 ≤ H+r) {u : α → ℂ} (hu : u ∈ U)
    (corr : s.card * H ≤ ∑ i ∈ s, (z i * u i).re) :
    A * (H+r)^s.card + B ≤
      (A * exp ((r + 2*l*(K+1)^2*R)*s.card) + B) * exp (energy U K l s z) := by
  rw [add_mul, mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hA
    have h := add_one_le_exp (H+r-1)
    rw [sub_add_cancel] at h
    refine (pow_le_pow_left₀ hHr h _).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith [energy_ge (K := K) hl hf z hu corr]
  · exact le_mul_of_one_le_right hB (one_le_exp (energy_nonneg hl hf z))

theorem bound (D : Finset τ) (a : τ → ℂ) (e : τ → α → ℕ) (ν : α → ℕ)
    (hK : 1 ≤ K) (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : Family U s R)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hcost : (r + 2*l*(K+1)^2*R + K⁻¹) * s.card +
      log U.card / l + (1+1/l) * exceptional s ν ≤ ε * s.card)
    (h : ∀ z : α → ℂ, (∀ i ∈ s, ‖z i‖ ≤ K) → ∃ H : ℝ, 0 ≤ H ∧
      (∃ u ∈ U, s.card * H ≤ ∑ i ∈ s, (z i * u i).re) ∧
      ‖poly D a e s z‖ ≤ A * (H+r)^s.card + B) :
    ‖coefficient D a e s ν‖ ≤ (A+B) * exp ((-1+ε)*s.card) := by
  have hc : 0 ≤ A * exp ((r + 2*l*(K+1)^2*R)*s.card) + B := by positivity
  refine (extract D a e s ν ⟨_,hf.zero⟩ hK hl hc ?_).trans ?_
  · intro z hz
    obtain ⟨H,hH,⟨u,hu,hu'⟩,hp⟩ := h z hz
    exact hp.trans (polynomial_energy hl hA hB hf z (add_nonneg hH hr) hu hu')
  · rw [add_mul, add_mul A B, mul_assoc, ← exp_add]
    have h1 := charge_sum hK l s ν
    have h2 : 0 ≤ (r + 2*l*(K+1)^2*R)*(s.card : ℝ) := by positivity
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hA
      rw [exp_le_exp]
      linarith
    · apply mul_le_mul_of_nonneg_left _ hB
      rw [exp_le_exp]
      linarith

/-- Choose K and r before the mean-square bound. With four exceptional
labels the threshold can depend on R, but not on the coefficients or the
support of the polynomial. -/
theorem parameters (hε : 0 < ε) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ R : ℝ, 0 ≤ R → ∃ l δ : ℝ, 0 < l ∧ 0 < δ ∧ ∃ N : ℕ,
        ∀ n M m : ℕ, N ≤ n → log M ≤ δ*n → m ≤ 4 →
          (r + 2*l*(K+1)^2*R + K⁻¹) * n +
            log M / l + (1+1/l) * m ≤ ε * n := by
  let t := ε/5
  have ht : 0 < t := by unfold t; positivity
  let K := 1+t⁻¹
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk : K⁻¹ ≤ t := by
    rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < K)]
    unfold K
    rw [mul_add, mul_inv_cancel₀ ht.ne']
    linarith
  refine ⟨K, min 1 t, hK, lt_min zero_lt_one ht, min_le_left _ _, ?_⟩
  intro R hR
  let l := t / (1+2*(K+1)^2*R)
  have hl : 0 < l := by unfold l; positivity
  have hcost : 2*l*(K+1)^2*R ≤ t := by
    have h : l * (1+2*(K+1)^2*R) = t := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+1/l) * 4 / t)
  refine ⟨l, t*l, hl, by positivity, N, ?_⟩
  intro n M m hn hM hm
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ 4 := by exact_mod_cast hm
  have h1 : log M / l ≤ t*n := by
    rw [div_le_iff₀ hl]
    linarith
  have h2 := mul_le_mul_of_nonneg_right
    (show min 1 t + 2*l*(K+1)^2*R + K⁻¹ ≤ 3*t by linarith [min_le_right 1 t])
    (Nat.cast_nonneg (α := ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 1+1/l)
  have h4 := (div_lt_iff₀ ht).mp (hN.trans_le hn')
  have h5 : 5*t*n = ε*n := by unfold t; ring
  linarith

end Niceness.Audit.Circle
