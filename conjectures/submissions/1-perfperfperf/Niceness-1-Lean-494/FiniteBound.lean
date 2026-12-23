import Bands

/-!
# A fixed accuracy suffices for the requested inequality
The three inequalities here are sufficient at a single base. They may be
proved with different parameter choices at different bases or inventories.
This file does not postulate their truth.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Finset

structure Bounds (p : Params) (b : ℕ) (t : Target b) : Prop where
  nonneg : 0 ≤ p.η
  small : p.η ≤ 1/20
  coefficient :
    5 * |factor t * (actual b - projected p b).coeff (index b t)| ≤ mainTerm b
  permutation : ∀ n ∈ A b, 0 < assignments p b n t →
    5 * |tokenSum p b n t - mainPerInjection b (exteriorSize p b)| ≤
      mainPerInjection b (exteriorSize p b)
  exterior :
    5 * |(∑ n ∈ A b, assignments p b n t) - expectedInjections b (exteriorSize p b)| ≤
      expectedInjections b (exteriorSize p b)

theorem finite_bounds {p : Params} {b : ℕ} (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (he : Even b) {t : Target b} (h : Bounds p b t) :
    11 * mainTerm b ≤ 25 * observed b t ∧ 25 * observed b t ≤ 41 * mainTerm b := by
  have hc := h.coefficient
  rw [discrepancy_eq p b t hb he] at hc
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hs : 0 ≤ mainPerInjection b (exteriorSize p b) := by
    unfold mainPerInjection
    have : 0 ≤ (b:ℝ)-1 := by linarith
    positivity
  by_cases ha : (A b).Nonempty
  · obtain ⟨n, hn⟩ := ha
    have room := has_room h.nonneg h.small hf hn
    have hn' := ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1
    have hr : exteriorSize p b ≤ b := by unfold exteriorSize; unfold Room at room; omega
    let S := ∑ n ∈ A b, model p b n t
    have hS : 5 * |S - mainTerm b| ≤ mainTerm b := by
      unfold S model
      rw [← mul_sum, ← product_formula hr, ← mul_sub, abs_mul, abs_of_nonneg hs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h.exterior hs
    have hv : 5 * |value p b t - S| ≤ S := by
      unfold value S
      rw [← sum_sub_distrib]
      apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 5)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro a hmem
      have hz := (assignments_bounds p b a t).1
      rw [local_tokens p hb he hmem (has_room h.nonneg h.small hf hmem) t, model,
          mul_comm (mainPerInjection _ _), ← mul_sub, abs_mul, abs_of_nonneg hz, mul_left_comm]
      rcases hz.eq_or_lt with hzero|hpos
      · simp [← hzero]
      · exact mul_le_mul_of_nonneg_left (h.permutation a hmem hpos) hz
    constructor <;> linarith [le_abs_self (observed b t - value p b t),
      neg_le_abs (observed b t - value p b t), le_abs_self (value p b t - S),
      neg_le_abs (value p b t - S), le_abs_self (S - mainTerm b), neg_le_abs (S - mainTerm b)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha, mainTerm, observed]

theorem finite_conclusion {b : ℕ} (hf : b ∈ powTwoFamily)
    (h : ∀ t : Target b, ∃ p, Bounds p b t) :
    Q b 2 3 1 ≤ b / 2 * (b / 2 - 1) * Q b 2 3 0 := by
  have hbe : 2 ≤ b ∧ Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact ⟨by have := Nat.lt_two_pow_self (n := k); omega, even_two.pow_of_ne_zero (by omega)⟩
  have ⟨hb, he⟩ := hbe
  apply q_one_bound hb he
  intro r hr
  obtain ⟨p,hp⟩ := h none
  obtain ⟨q,hq⟩ := h (some ⟨r,hr⟩)
  have low := (finite_bounds hf hb he hp).1
  have high := (finite_bounds hf hb he hq).2
  rw [observed_ordinary hb] at low
  rw [observed_swap r hr] at high
  have h' : (profileCount b r.1 r.2 : ℝ) ≤ (niceList b).length := by
    linarith [Nat.cast_nonneg (α := ℝ) (profileCount b r.1 r.2)]
  exact_mod_cast h'

theorem fixed_accuracy
    (h : ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∀ t : Target b, ∃ p, Bounds p b t) :
    Niceness.conj1 := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B, fun b hf hb => finite_conclusion hf (hB b hf hb)⟩

end Niceness.Audit.Joint
