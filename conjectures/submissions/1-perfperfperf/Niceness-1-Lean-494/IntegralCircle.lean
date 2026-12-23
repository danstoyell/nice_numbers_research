import Mathlib

/-!
# Cauchy extraction with an exponential weight

For the linear coefficient multiply by the entire function
`(1 + z * F) * exp (-z * F)`. Its value at zero is one and its derivative
at zero is zero. The vector chosen at this step may therefore depend on
all the variables still present in the polynomial.
-/

noncomputable section
namespace Niceness.Audit.Circle

open Finset Real

variable {τ : Type*} (D : Finset τ) (a : τ → ℂ) (e : τ → ℕ)

def line (z : ℂ) := ∑ d ∈ D, a d * z ^ e d

def take (q : ℕ) := ∑ d ∈ D, a d * (if q = e d then 1 else 0)

theorem line_diff : Differentiable ℂ (line D a e) := by
  unfold line
  fun_prop

theorem line_at_zero (q : ℕ) :
    iteratedDeriv q (line D a e) 0 = (q.factorial : ℂ) * take D a e q := by
  unfold line take
  rw [iteratedDeriv_fun_sum (by intros; fun_prop), mul_sum]
  apply sum_congr rfl
  intro d _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · rw [h, mul_one, mul_comm]
  · simp

theorem take_le {C K : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (q : ℕ)
    (h : ∀ z : ℂ, ‖z‖ = K → ‖line D a e z‖ ≤ C) :
    ‖take D a e q‖ ≤ C := by
  have h₀ : 0 < K := by linarith
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := 0) q h₀ (line_diff D a e).diffContOnCl
      (C := C) (fun z hz => h z (by simpa [Metric.mem_sphere] using hz))
  rw [line_at_zero, norm_mul, Complex.norm_natCast] at ht
  have hq : 0 < (q.factorial : ℝ) := by positivity
  exact (mul_le_mul_iff_right₀ hq).mp
    (ht.trans (div_le_self (by positivity) (one_le_pow₀ hK)))

def tilt (F z : ℂ) := (1 + z * F) * Complex.exp (-(z * F))

theorem tilt_at_zero (F : ℂ) : HasDerivAt (tilt F) 0 0 := by
  have hd := (hasDerivAt_id' (0:ℂ)).mul_const F
  unfold tilt
  simpa using (hd.const_add 1).fun_mul hd.neg.cexp

theorem tilt_le {K : ℝ} (hK : 0 < K) {z : ℂ} (hz : ‖z‖ = K) (F : ℂ) :
    ‖tilt F z‖ ≤ K * exp (‖F‖ - (z*F).re + K⁻¹ - 1) := by
  rw [tilt, norm_mul, Complex.norm_exp, Complex.neg_re]
  have h : ‖1 + z*F‖ ≤ K * exp (‖F‖ + K⁻¹ - 1) := by
    apply (norm_add_le (1:ℂ) (z*F)).trans
    rw [norm_one, norm_mul, hz]
    calc
      _ = K * (‖F‖ + K⁻¹ - 1 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hK.le
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem take_one_le {K C V : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (F : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = K → ‖line D a e z‖ ≤ C * exp (V + (z*F).re - ‖F‖)) :
    ‖take D a e 1‖ ≤ C * exp (V + K⁻¹ - 1) := by
  let f := fun z => line D a e z * tilt F z
  have hd : Differentiable ℂ f := (line_diff D a e).mul (by unfold tilt; fun_prop)
  have hd₀ : deriv f 0 = take D a e 1 := by
    have hline : deriv (line D a e) 0 = take D a e 1 := by
      simpa using line_at_zero D a e 1
    simpa [f, hline, tilt] using
      (((line_diff D a e) 0).hasDerivAt.fun_mul (tilt_at_zero F)).deriv
  have hbound : ∀ z ∈ Metric.sphere (0:ℂ) K, ‖f z‖ ≤
      C * exp (V + K⁻¹ - 1) * K := by
    intro z hz
    have hz' : ‖z‖ = K := by simpa [Metric.mem_sphere] using hz
    unfold f
    rw [norm_mul]
    refine (mul_le_mul (h z hz') (tilt_le hK hz' F) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← exp_add, show V + (z*F).re - ‖F‖ +
      (‖F‖ - (z*F).re + K⁻¹ - 1) = V + K⁻¹ - 1 by ring]
    ring
  have ht := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hK hd.diffContOnCl hbound
  rwa [hd₀, mul_div_cancel_right₀ _ hK.ne'] at ht

end Niceness.Audit.Circle
