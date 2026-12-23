import Mathlib

/-!
# Rounding one choice per block

The vectors in each block sum to zero. Choose one with nonpositive
inner product with the current running sum. The squared norm of the
final error is bounded by the number of blocks times a uniform bound.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real
open scoped InnerProductSpace

variable {I J X : Type*} [Fintype J] [Nonempty J] [Fintype X]

theorem round_step (f : J → X → ℂ) (hf : ∀ x, ∑ j, f j x = 0) (v : X → ℂ) :
    ∃ j, ∑ x, ⟪v x, f j x⟫_ℝ ≤ 0 := by
  by_contra! h
  have hpos := sum_pos (s := univ) (fun j _ => h j) univ_nonempty
  rw [sum_comm] at hpos
  simp only [← inner_sum, hf, inner_zero_right, sum_const_zero] at hpos
  exact lt_irrefl _ hpos

theorem round_zero (s : Finset I) (f : I → J → X → ℂ) (h : ∀ i x, ∑ j, f i j x = 0)
    {C : ℝ} (hf : ∀ i j x, ‖f i j x‖ ≤ C) :
    ∃ a : I → J, ∑ x, ‖∑ i ∈ s, f i (a i) x‖^2 ≤ s.card * (Fintype.card X : ℝ) * C^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨fun _ => j, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := ih
    let v := fun x => ∑ k ∈ s, f k (a k) x
    obtain ⟨j,hj⟩ := round_step (f i) (h i) v
    let a' := Function.update a i j
    have hsum (x : X) : ∑ k ∈ insert i s, f k (a' k) x = v x + f i j x := by
      rw [sum_insert hi, add_comm, show a' i = j from Function.update_self _ _ _]
      congr 1
      exact sum_congr rfl fun k hk => by
        rw [show a' k = a k from Function.update_of_ne (by rintro rfl; contradiction) _ _]
    have hn : ∑ x, ‖f i j x‖^2 ≤ (Fintype.card X : ℝ) * C^2 := by
      simpa using sum_le_sum (s := univ)
        (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf i j x) 2)
    refine ⟨a',?_⟩
    simp only [hsum, norm_add_sq_real, sum_add_distrib, ← mul_sum, card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    change ∑ x, ‖v x‖^2 ≤ _ at ha
    linarith

variable [Fintype I]

theorem round_blocks (f : I → J → X → ℂ) {C : ℝ} (hf : ∀ i j x, ‖f i j x‖ ≤ C) :
    ∃ a : I → J, ∑ x, ‖(∑ i, ∑ j, f i j x) -
      (∑ i, (Fintype.card J : ℂ) * f i (a i) x)‖^2 ≤
      (Fintype.card I : ℝ) * Fintype.card X * (2 * Fintype.card J * C)^2 := by
  let g := fun i j x => (∑ k, f i k x) - (Fintype.card J : ℂ) * f i j x
  have hg (i : I) (x : X) : ∑ j, g i j x = 0 := by
    simp [g, sum_sub_distrib, ← mul_sum]
  have hb (i : I) (j : J) (x : X) : ‖g i j x‖ ≤ 2 * Fintype.card J * C := by
    apply (norm_sub_le _ _).trans
    have h1 : ‖∑ k, f i k x‖ ≤ Fintype.card J * C :=
      (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := univ) (fun k _ => hf i k x))
    rw [norm_mul, Complex.norm_natCast]
    linarith [mul_le_mul_of_nonneg_left (hf i j x) (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]
  obtain ⟨a,ha⟩ := round_zero univ g hg hb
  exact ⟨a, by simpa only [g, sum_sub_distrib, card_univ] using ha⟩

theorem to_mean_error (u : X → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∑ x, ‖u x‖^2 ≤ Fintype.card X * δ^2) :
    ∑ x, ‖u x‖ ≤ Fintype.card X * δ := by
  have h' := sum_nonneg (s := univ) fun x _ => sq_nonneg (δ - ‖u x‖)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul] at h'
  apply (mul_le_mul_iff_right₀ hδ).mp
  linarith

end Niceness.Audit.Circle
