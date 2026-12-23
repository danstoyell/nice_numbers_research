import WeylLinear

/-!
# Shift estimates

Freeze the high digits before applying Cauchy. Summation by parts uses only
the variation on 0,…,N and two endpoints, even if the translate is longer
than the summation interval.
-/

namespace Niceness.Audit.Weyl
open Finset
noncomputable section

variable {K V : ℝ} {B N M : ℕ} {f Z : ℕ → ℂ}

theorem window {U : ℝ} (hu : 0 < U) (hn : 2*U ≤ N) :
    ∃ M : ℕ, 0 < (M:ℝ) ∧ M*U ≤ N ∧ (N:ℝ) ≤ 2*M*U := by
  let M := ⌊(N:ℝ)/U⌋₊
  have e : 2 ≤ (N:ℝ)/U := (le_div_iff₀ hu).mpr hn
  have h : (N:ℝ)/U < M + 1 := Nat.lt_floor_add_one _
  exact ⟨M, by linarith, (le_div_iff₀ hu).mp (Nat.floor_le (by positivity)),
    (div_le_iff₀ hu).mp (by linarith)⟩

theorem segment_unit (hf : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_card_nsmul (range N) (fun n => ‖f n‖) 1 (fun n _ => hf n)

theorem shift_once (hf : ∀ n, ‖f n‖ ≤ 1) (hz : ∀ n, ‖Z n‖ ≤ 1)
    (hv : ∑ n ∈ range N, ‖Z (n+1)-Z n‖ ≤ V) :
    ‖(∑ n ∈ range N, Z n * f n) - ∑ n ∈ range N, Z n * f (n+1)‖ ≤ 2+V := by
  have e : (∑ n ∈ range N, Z n * f n) - ∑ n ∈ range N, Z n * f (n+1) =
      -(Z N * f N - Z 0 * f 0) + ∑ n ∈ range N, (Z (n+1)-Z n) * f (n+1) := by
    rw [← sum_range_sub (fun n => Z n * f n) N,← sum_sub_distrib,← sum_neg_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ((norm_sum_le _ _).trans ((sum_le_sum ?_).trans hv))
  · rw [norm_neg]
    apply (norm_sub_le _ _).trans
    have h (n : ℕ) : ‖Z n*f n‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hf n)).trans (hz n)
    linarith [h N,h 0]
  intro n _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf _)

theorem shift_many (hf : ∀ n, ‖f n‖ ≤ 1) (hz : ∀ n, ‖Z n‖ ≤ 1)
    (hv : ∑ n ∈ range N, ‖Z (n+1)-Z n‖ ≤ V) (h : ℕ) :
    ‖(∑ n ∈ range N, Z n * f n) - ∑ n ∈ range N, Z n * f (n+h)‖ ≤ (2+V)*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (∑ n ∈ range N, Z n * f (n+h)) _).trans
    apply add_le_add ih
    simpa only [Nat.add_right_comm _ 1 _,Nat.add_assoc] using
      (shift_once (f:=fun n => f (n+h)) (fun n => hf _) hz hv)

theorem shift_large (hk : 0 < K) (hf : ∀ n, ‖f n‖ ≤ 1) (hz : ∀ n, ‖Z n‖ ≤ 1)
    (hv : ∑ n ∈ range N, ‖Z (n+1)-Z n‖ ≤ V)
    (hwin : 2*K*(2+V)*B*M ≤ N)
    (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, Z n * f n‖) :
    (N:ℝ)*M ≤ 2*K * ‖∑ n ∈ range N, Z n * ∑ j ∈ range M, f (n+B*j)‖ := by
  have vp : 0 ≤ V := (sum_nonneg (fun _ _ => norm_nonneg _)).trans hv
  let C := ∑ n ∈ range N, Z n * f n
  let D := ∑ n ∈ range N, Z n * ∑ j ∈ range M, f (n+B*j)
  have e : ‖(M:ℂ)*C-D‖ ≤ (M:ℝ)*((2+V)*(B*M)) := by
    unfold D
    simp only [mul_sum]
    rw [sum_comm,← nsmul_eq_mul,← card_range M,← sum_const,card_range,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← card_range M,← sum_const,card_range]
    apply sum_le_sum
    intro j hj
    apply (shift_many hf hz hv (B*j)).trans
    rw [Nat.cast_mul]
    gcongr
    exact (mem_range.mp hj).le
  have a := (norm_le_norm_sub_add ((M:ℂ)*C) D).trans (add_le_add_left e _)
  rw [norm_mul,Complex.norm_natCast] at a
  change (N:ℝ) ≤ K * ‖C‖ at h
  change (N:ℝ)*M ≤ 2*K * ‖D‖
  linarith only [mul_le_mul_of_nonneg_left a hk.le,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_right hwin (Nat.cast_nonneg (α:=ℝ) M)]

theorem extract_linear (hk : 0 < K) (hn : 0 < (N:ℝ))
    (hf : ∀ n, ‖f n‖ ≤ 1) {g : ℕ → ℂ}
    (h : (N:ℝ)*M ≤ 2*K * ‖∑ n ∈ range N, ∑ j ∈ range M, f (n+B*j)‖)
    (he : ∀ n ∈ range N, ∀ j ∈ range M, ‖f (n+B*j)-f n*g j‖ ≤ 1/(4*K)) :
    (M:ℝ) ≤ 4*K * ‖∑ j ∈ range M, g j‖ := by
  let A := ∑ n ∈ range N, ∑ j ∈ range M, f (n+B*j)
  let D := (∑ n ∈ range N, f n)*(∑ j ∈ range M, g j)
  have e : ‖A-D‖ ≤ (N:ℝ)*(M*(1/(4*K))) := by
    unfold A D
    rw [sum_mul,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← card_range N,← sum_const,card_range]
    apply sum_le_sum
    intro n hn
    rw [mul_sum,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range M)
      (fun j => ‖f (n+B*j)-f n*g j‖) (1/(4*K)) (he n hn)
  have a := (norm_le_norm_sub_add A D).trans
    (add_le_add e (show ‖D‖ ≤ (N:ℝ)*‖∑ j ∈ range M, g j‖ by
      unfold D; rw [norm_mul]; gcongr; exact segment_unit hf _))
  apply le_of_mul_le_mul_left _ hn
  have t := h.trans (mul_le_mul_of_nonneg_left a (by positivity))
  have p : K*((N:ℝ)*(M*(1/(4*K)))) = (N:ℝ)*M/4 := by field_simp
  linarith only [t,p]

end
end Niceness.Audit.Weyl
