import IntegralShift

/-!
# Real-frequency correlations of the digit masks

The short-shift argument works for all positive sizes. In the distance
case, expanding a squared norm gives the correlation estimate directly.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint
open scoped ComplexConjugate

theorem real_fourier {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ b ≥ N, ∀ [NeZero b] (F : Fin b → ℂ),
      Contour.Bounded F → Dual.gowersNorm 2 F ≤ δ →
      ∀ x : ℝ, ‖∑ d : Fin b, F d * Joint.wave (-(x*d.val))‖ ≤ ε*b := by
  let t := min (1/2) (ε/4)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht2 : t ≤ ε/4 := min_le_right _ _
  refine ⟨t*ε/2,by positivity,1,?_⟩
  intro b hb inst F hF hu x
  have hb' : 0 < (b:ℝ) := by positivity
  let m : Fin b := ⟨⌊t*b⌋₊, Nat.floor_lt (by positivity) |>.mpr
    (by simpa using mul_lt_mul_of_pos_right ht1 hb')⟩
  let s := Iic m
  have hs : ∀ h ∈ s, (h.val:ℝ) ≤ t*b := by
    intro h hh
    exact (Nat.cast_le.mpr (show h.val ≤ m.val from (show h ≤ m from mem_Iic.mp hh))).trans
      (Nat.floor_le (by positivity))
  have hcount : t*b < (s.card:ℝ) := by
    rw [show s.card = m.val + 1 from Fin.card_Iic m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpos := (mul_pos ht hb').trans hcount
  have hv := averaged_shift hF x (by positivity : 0 < t*ε/2) hu s hs
  apply (mul_le_mul_iff_right₀ hpos).mp
  refine hv.trans ?_
  linarith [mul_le_mul_of_nonneg_right ht2
    (by positivity : 0 ≤ (s.card:ℝ)*b),
    mul_le_mul_of_nonneg_right hcount.le (by positivity : 0 ≤ ε*b)]

private theorem unit_phase (z : ℂ) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ (z * conj ξ).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div, Complex.norm_of_nonneg hp.le, div_self hp.ne']
  · rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq,
      mul_div_cancel_right₀ _ hp.ne']

theorem far_fourier {b : ℕ} {ζ : ℝ} {F : Fin b → ℂ}
    (h : Contour.Bounded F) (hf : Far F ζ) (x : ℝ) :
    ‖∑ d : Fin b, F d * Joint.wave (-(x*d.val))‖ ≤ (1-ζ^2/2)*b := by
  let C := ∑ d : Fin b, F d * Joint.wave (-(x*d.val))
  obtain ⟨ξ,hξ,hC⟩ := unit_phase C
  let χ := fun i : Fin b => ξ * wave (x*i.val)
  have hp : Phased χ := by
    refine ⟨ξ,2*π*x,hξ,?_⟩
    intro i
    unfold χ wave
    rw [← mul_assoc]
  have hsum : ∑ i, (F i * conj (χ i)).re = ‖C‖ := by
    rw [← hC]
    unfold C
    rw [sum_mul]
    change _ = Complex.reCLM _
    rw [map_sum]
    refine sum_congr rfl ?_
    intro i _
    have he : conj (wave (x * i.val)) = wave (-(x*i.val)) := by
      simp [wave, ← Complex.exp_conj, map_ofNat]
    unfold χ
    rw [Complex.reCLM_apply, map_mul, he]
    congr 1
    ring
  have he (i : Fin b) : ‖F i - χ i‖^2 ≤ 2 - 2*(F i * conj (χ i)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, phased_norm hp]
    nlinarith [h i, norm_nonneg (F i)]
  have ht := (hf χ hp).trans (sum_le_sum (s := univ) (fun i _ => he i))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum, hsum] at ht
  change ‖C‖ ≤ _
  linarith

end Niceness.Audit.Circle

#print axioms Niceness.Audit.Circle.real_fourier
#print axioms Niceness.Audit.Circle.far_fourier
