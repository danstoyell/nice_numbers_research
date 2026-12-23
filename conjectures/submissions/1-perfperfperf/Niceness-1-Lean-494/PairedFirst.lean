import PairedCell

noncomputable section
namespace Niceness.Audit.Paired
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {Q L N S : ℕ} {U f : ℕ → ℂ}

theorem first (hq : 0 < Q) (base : N = Q*L) (hs : S ≤ L)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hf : ∀ i, N ≤ i → f i = 0) :
    (S:ℝ)^2 * ‖∑ n ∈ range N, U (n%Q)*f n‖^2 ≤
      4*N*(S:ℝ)*∑ d ∈ range S, ‖corr N (Q*d) f‖ := by
  subst N
  have h := classAB hq U f hu hf (fun _ => 1) (fun _ => (one_mul S).le.trans hs)
  rw [Nat.cast_mul]
  apply h.trans
  rw [mul_assoc (4*((Q:ℝ)*L)),mul_sum _ _ (S:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro d _
  simp only [stepAB,one_mul,← Complex.re_sum]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _)).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le S d)) (norm_nonneg _)

theorem fourth (hq : 0 < Q) (base : N = Q*L) (hs : S ≤ L) (sp : 0<S)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hf : ∀ i, N ≤ i → f i = 0) :
    (S:ℝ)*‖∑ n ∈ range N, U (n%Q)*f n‖^4 ≤
      16*(N:ℝ)^2*∑ d ∈ range S, ‖corr N (Q*d) f‖^2 := by
  have e := first hq base hs hu hf
  have z := sq_le_sq₀ (by positivity) (by positivity) |>.mpr e
  have c := sum_mul_sq_le_sq_mul_sq (range S) (fun _ => (1:ℝ)) (fun d => ‖corr N (Q*d) f‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at c
  apply le_of_mul_le_mul_left _ (show 0 < (S:ℝ)^3 by positivity)
  have t := mul_le_mul_of_nonneg_left c (show 0 ≤ (4*N*(S:ℝ))^2 by positivity)
  linarith only [z,t]

end Niceness.Audit.Paired
