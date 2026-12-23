import WeylShift

/-!
# Large correlations from a translated mean

Cauchy in n discards all weights before differencing. It supplies a fixed
translate z and many partners i, so a cubic phase leaves a quadratic sum
on a full interval.
-/

namespace Niceness.Audit.Weyl
open Finset Niceness.C3
open scoped Classical
noncomputable section
variable {K : ℝ} {N M : ℕ}

theorem second_moment (P : ℕ → ℕ → ℝ)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖∑ n ∈ range N, w n * ∑ i ∈ range M, turnZ (P n i)‖^2 ≤
      (N:ℝ) * ∑ z ∈ range M, ∑ i ∈ range M, ‖∑ n ∈ range N, turnZ (P n i-P n z)‖ := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq (range N) (fun n => ‖w n‖)
    (fun n => ‖∑ i ∈ range M, turnZ (P n i)‖)).trans
  refine mul_le_mul ?_ ?_ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · simpa using sum_le_card_nsmul (range N) (fun n => ‖w n‖^2) 1 (fun n _ =>
      pow_le_one₀ (norm_nonneg _) (hw n))
  have e : ((∑ n ∈ range N, ‖∑ i ∈ range M, turnZ (P n i)‖^2 : ℝ) : ℂ) =
      ∑ z ∈ range M, ∑ i ∈ range M, ∑ n ∈ range N, turnZ (P n i-P n z) := by
    simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,mul_sum,sum_mul,
      sub_eq_add_neg,turn_add,turn_neg]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have h := congrArg norm e
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at h
  rw [h]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))

theorem many_in_row {F : ℕ → ℝ} (hk : 100 ≤ K) (hn : 0 < (N:ℝ)) (hm : 0 < (M:ℝ))
    (hf : ∀ i, F i ≤ N) (h : (N:ℝ)*M ≤ 4*K^2 * ∑ i ∈ range M, F i) :
    ∃ S ⊆ range M, (M:ℝ) ≤ K^3 * S.card ∧ ∀ i ∈ S, (N:ℝ) ≤ K^3 * F i := by
  let p := fun i => (N:ℝ) ≤ K^3 * F i
  let S := (range M).filter p
  refine ⟨S,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have kp : 0 < K := by linarith
  have g : K^3 * (∑ i ∈ range M, F i) ≤ M*(N:ℝ)+S.card*(K^3*N) := by
    calc
      _ ≤ ∑ i ∈ range M, ((N:ℝ) + if p i then K^3*N else 0) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        split_ifs with ha
        · exact le_add_of_nonneg_of_le hn.le (mul_le_mul_of_nonneg_left (hf i) (by positivity))
        rw [add_zero]
        exact (not_le.mp ha).le
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,
        nsmul_eq_mul,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left h kp.le,g,
    mul_le_mul_of_nonneg_right (show 8 ≤ K by linarith) (mul_nonneg hn.le hm.le)]

theorem many_correlations (P : ℕ → ℕ → ℝ) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (hk : 100 ≤ K) (hn : 0 < (N:ℝ)) (hm : 0 < (M:ℝ))
    (h : (N:ℝ)*M ≤ 2*K * ‖∑ n ∈ range N, w n * ∑ i ∈ range M, turnZ (P n i)‖) :
    ∃ z ∈ range M, ∃ S ⊆ range M, (M:ℝ) ≤ K^3 * S.card ∧
      ∀ i ∈ S, (N:ℝ) ≤ K^3 * ‖∑ n ∈ range N, turnZ (P n i-P n z)‖ := by
  let C := fun z i => ‖∑ n ∈ range N, turnZ (P n i-P n z)‖
  let R := fun z => ∑ i ∈ range M, C z i
  obtain ⟨z,hz,hz'⟩ := (range M).exists_max_image R
    (nonempty_range_iff.mpr (by exact_mod_cast hm.ne'))
  refine ⟨z,hz,many_in_row (F:=C z) hk hn hm (fun i => segment_unit
    (f:=fun n => turnZ (P n i-P n z)) (by simp [turn_norm]) N) ?_⟩
  have hr : (∑ i ∈ range M, R i) ≤ M*R z := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range M) R (R z) hz'
  have e : ‖∑ n ∈ range N, w n * ∑ i ∈ range M, turnZ (P n i)‖^2 ≤
      (N:ℝ)*(M*R z) := (second_moment P w hw).trans (mul_le_mul_of_nonneg_left hr hn.le)
  have d := pow_le_pow_left₀ (mul_nonneg hn.le hm.le) h 2
  rw [mul_pow (2*K)] at d
  change (N:ℝ)*M ≤ 4*K^2 * R z
  apply le_of_mul_le_mul_left _ (mul_pos hn hm)
  linarith only [d,mul_le_mul_of_nonneg_left e (sq_nonneg (2*K))]

end
end Niceness.Audit.Weyl
