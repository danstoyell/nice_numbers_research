import IntegralCharacter

/-! # A bilinear convolution bound by the U² norm -/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

def autoCorr (f : G → ℂ) (h : G) := 𝔼 x, f x * conj (f (x+h))

theorem cube_two (f : G → ℂ) :
    Dual.cubePower 2 f = 𝔼 h, ‖autoCorr f h‖^2 := by
  rw [Dual.cubePower, Dual.cubeMean_succ 1, Complex.re_expect]
  apply Fintype.expect_equiv (Equiv.funUnique (Fin 1) G)
  intro h
  have hU : (univ : Finset (Finset (Fin 1))) = {∅,{0}} := by decide
  rw [Complex.ofReal_re, hU]
  simp [Dual.vertex, autoCorr, Equiv.funUnique_apply, Fin.default_eq_zero]

theorem shift_pair (f : G → ℂ) (h k : G) :
    𝔼 x, f (x+h) * conj (f (x+k)) = autoCorr f (k-h) := by
  apply Fintype.expect_equiv (Equiv.addRight h)
  intro x
  simp [add_assoc]

omit [AddCommGroup G] in
theorem mean_sq [Nonempty G] (v : G → ℝ) :
    (𝔼 i, v i)^2 ≤ 𝔼 i, (v i)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) v

omit [AddCommGroup G] in
theorem mean_mul_conj (v : G → ℂ) :
    ‖𝔼 i, v i‖^2 = 𝔼 i, 𝔼 k, (v i * conj (v k)).re := by
  have he : conj (𝔼 i, v i) = 𝔼 i, conj (v i) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  have h := (Fintype.expect_mul_expect v (fun k => conj (v k)))
  rw [← he, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  simpa only [Complex.ofReal_re, Complex.re_expect] using congrArg Complex.re h

theorem average_pair_bound (f a : G → ℂ) (ha : Contour.Bounded a) :
    𝔼 x, ‖𝔼 h, f (x+h) * a h‖^2 ≤ 𝔼 h, ‖autoCorr f h‖ := by
  have aux (h k : G) :
      𝔼 x, (f (x+h) * a h * conj (f (x+k) * a k)).re ≤ ‖autoCorr f (k-h)‖ := by
    have he (x : G) : f (x+h) * a h * conj (f (x+k) * a k) =
        f (x+h) * conj (f (x+k)) * (a h * conj (a k)) := by rw [map_mul]; ring
    simp_rw [he]
    rw [← Complex.re_expect, ← expect_mul, shift_pair]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (ha h)).trans (ha k))
  simp_rw [mean_mul_conj]
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro h _
  rw [expect_comm]
  have he : 𝔼 k, ‖autoCorr f (k-h)‖ = 𝔼 k, ‖autoCorr f k‖ :=
    Fintype.expect_equiv (Equiv.subRight h) _ _ (fun k => rfl)
  exact (expect_le_expect (fun k _ => aux h k)).trans_eq he

theorem convolution_bound (f a c : G → ℂ) (ha : Contour.Bounded a) (hc : Contour.Bounded c)
    {δ : ℝ} (hδ : 0 < δ) (hf : Dual.gowersNorm 2 f ≤ δ) :
    ‖𝔼 x, c x * 𝔼 h, f (x+h) * a h‖ ≤ δ := by
  let v := fun x => 𝔼 h, f (x+h) * a h
  have he : ‖𝔼 x, c x * v x‖ ≤ 𝔼 x, ‖v x‖ := by
    refine (norm_average _).trans (expect_le_expect ?_)
    intro x _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc x)
  have h₁ := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (mean_sq (fun x => ‖v x‖))
  have h₂ := h₁.trans (average_pair_bound f a ha)
  have h₃ := (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans (mean_sq (fun h => ‖autoCorr f h‖))
  rw [← cube_two, ← Dual.gowersNorm_pow (by decide : 0 < 2)] at h₃
  have hnonneg : 0 ≤ Dual.gowersNorm 2 f := Real.rpow_nonneg
    (Dual.cubePower_nonneg (by decide) _) _
  have h₄ := h₃.trans (pow_le_pow_left₀ hnonneg hf _)
  rw [← pow_mul] at h₄
  exact le_of_pow_le_pow_left₀ (by decide : 2*2 ≠ 0) hδ.le h₄

end Niceness.Audit.Circle
