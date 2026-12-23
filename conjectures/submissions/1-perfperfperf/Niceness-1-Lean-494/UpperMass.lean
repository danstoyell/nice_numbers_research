import UpperWave

/-! # Uniform mass of the Fejér weight on each cell -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 4000

variable {R P W c : ℕ} {j : ℤ}
namespace Cell

theorem freq_hi (h : Cell R P W c) (hj : |j| ≤ modes R) :
    |freq P c j| ≤ (R:ℝ)^150/P := by
  rw [freq, abs_neg, abs_div, Nat.abs_cast,abs_mul,abs_of_nonneg (by positivity : 0≤3*(c:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : 3 * (c:ℝ) * |(j:ℝ)| ≤ R * (R:ℝ)^125 * (R:ℝ)^24 := by
    have h1 : (3:ℝ) ≤ R := by exact_mod_cast (show 3≤R by linarith [h.large])
    have h2 : (c:ℝ) ≤ (R:ℝ)^125 := by exact_mod_cast h.high
    have h3 : |(j:ℝ)| ≤ (R:ℝ)^24 := by unfold modes at hj; exact_mod_cast hj
    gcongr
  exact hh.trans_eq (by rw [←pow_succ',←pow_add])

theorem freq_low (_h : Cell R P W c) (hn : j ≠ 0) : 3*(c:ℝ)/P ≤ |freq P c j| := by
  rw [freq,abs_neg,abs_div,Nat.abs_cast,abs_mul,abs_of_nonneg (by positivity : 0≤3*(c:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr hn; omega)

theorem freq_lo (h : Cell R P W c) (hn : j ≠ 0) : 1 ≤ |freq P c j| * nominal R W := by
  have hp := h.pp
  apply le_trans _ (mul_le_mul (h.freq_low hn)
    (Nat.cast_le (α := ℝ) |>.mpr h.cover) (by positivity) (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)]
  have : 1 ≤ (c:ℝ) := by exact_mod_cast h.cp
  linarith

theorem peak (h : Cell R P W c) (p : ℕ) (hn : j ≠ 0) (hj : |j| ≤ modes R) :
    ‖∑ i ∈ range W, turnZ (j * phaseDiff R P c p i)‖ ≤ charge R W := by
  obtain ⟨u,v,hv⟩ := h.phase_id p j
  simp_rw [hv]
  exact h.quad (h.freq_lo hn)
    ((h.freq_hi hj).trans (div_le_div_of_nonneg_right (h.grow' (by decide)) (by positivity))) u v

theorem mass_gap (h : Cell R P W c) (p : ℕ) :
    |(∑ i ∈ range W, weight R P c p i) - W| ≤ W/(R:ℝ)^2 := by
  have h₁ : ∀ j : ℤ, |j| < modes R →
      ‖(∑ i ∈ range W, turnZ (j * phaseDiff R P c p i + 0)) -
        (if j = 0 then (W:ℂ) else 0)‖ ≤ charge R W := by
    intro j hj
    by_cases hn : j = 0
    · subst j
      simpa [turnZ] using charge_pos R W
    simpa only [hn,↓reduceIte,add_zero,sub_zero] using h.peak p hn hj.le
  have ht := (transferAC h.jp W (phaseDiff R P c p) (fun _ => 0) (W:ℂ) h₁).trans h.cost_ok
  have he : turnZ 0 = 1 := by simp [turnZ]
  simp only [weightedAC,he,mul_one,← Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht

theorem mass (h : Cell R P W c) (p : ℕ) :
    ∑ i ∈ range W, weight R P c p i ≤ 2*(W:ℝ) := by
  have hw : (W:ℝ)/(R:ℝ)^2 ≤ W :=
    div_le_self (by positivity) (one_le_pow₀ h.r1)
  linarith [(abs_le.mp (h.mass_gap p)).2]

end Cell
end Niceness.Audit.Upper
