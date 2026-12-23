import ProgressionMode

/-! # Recovering complex interval discrepancy from nonnegative projections -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate Classical

variable {R : ℕ}

theorem direction (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c*z).re = ‖z‖ := by
  by_cases h : z=0
  · exact ⟨0,by simp,by simp [h]⟩
  refine ⟨conj z / ‖z‖,?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  · rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ←Complex.ofReal_div,Complex.ofReal_re,pow_two,mul_div_cancel_right₀ _
        (norm_ne_zero_iff.mpr h)]

def bias (R : ℕ) (w : ℕ → ℝ) (m : ℝ) (F : ℤ → ℂ) :=
  (∑ z ∈ range R, (w z : ℂ)*F z) - m*(∑ z ∈ range R, F z)

def driftSum (R : ℕ) (w : ℕ → ℝ) (m : ℝ) (F : ℤ → ℂ) (c : ℂ) :=
  (∑ z ∈ range R, w z * project c F z) - m*(∑ z ∈ range R, project c F z)

theorem drift_eq (w : ℕ → ℝ) (m : ℝ) (F : ℤ → ℂ) (c : ℂ) :
    driftSum R w m F c - driftSum R w m F (-c) =
      4*(c*bias R w m F).re := by
  unfold driftSum bias project
  rw [sub_sub_sub_comm,← mul_sub,←sum_sub_distrib,←sum_sub_distrib,mul_sub c]
  simp only [Complex.sub_re,mul_sum,Complex.re_sum,mul_sub (4:ℝ),neg_mul,Complex.neg_re]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [mul_left_comm c,Complex.re_ofReal_mul]
    ring
  · apply sum_congr rfl
    intro i _
    rw [mul_left_comm c,Complex.re_ofReal_mul]
    ring

theorem project_bias {w : ℕ → ℝ} {m E : ℝ} {F : ℤ → ℂ}
    (h : ∀ c, ‖c‖ ≤ 1 → |driftSum R w m F c| ≤ E) :
    ‖bias R w m F‖ ≤ E := by
  obtain ⟨c,hc,e⟩ := direction (bias R w m F)
  linarith [drift_eq (R:=R) w m F c,(abs_le.mp (h c hc)).2,
    (abs_le.mp (h (-c) (by simpa using hc))).1,norm_nonneg (bias R w m F)]

end Niceness.Audit.Progression
