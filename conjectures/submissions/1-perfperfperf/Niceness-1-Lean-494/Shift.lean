import NicenessConjectures.Lemmas

/-! A Cauchy step from the revised Section 7.
All randomness is finite. The desired shift may be a noninjective function
of its uniform seed. Previous shifts are fixed when applying the result. -/
namespace Niceness.Audit.Shift
open Finset
open scoped BigOperators ComplexConjugate
variable {X U : Type*} [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]

private theorem triangle (g : X → ℂ) : ‖𝔼 x, g x‖ ≤ 𝔼 x, ‖g x‖ := by
  simpa only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast] using
    div_le_div_of_nonneg_right (norm_sum_le (univ : Finset X) g)
      (show (0:ℝ) ≤ Fintype.card X by positivity)

theorem jensen (g : X → ℂ) : ‖𝔼 x, g x‖ ^ 2 ≤ 𝔼 x, ‖g x‖ ^ 2 := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (fun i => ‖g i‖)
  simp only [one_mul, one_pow, Fintype.expect_const] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (triangle g) 2).trans h

omit [Nonempty X] [Nonempty U] in
private theorem corr (f : X → U → ℂ) :
    (𝔼 x, ‖𝔼 u, f x u‖ ^ 2) =
     ‖𝔼 u, 𝔼 v, 𝔼 x, f x u * conj (f x v)‖ := by
  have h (x : X) : (𝔼 u, 𝔼 v, f x u * conj (f x v)) =
        ((‖𝔼 u, f x u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.expect_mul_expect, Complex.ofReal_pow, ← Complex.mul_conj']
    congr 1
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  have eq : (𝔼 u, 𝔼 v, 𝔼 x, f x u * conj (f x v)) =
      𝔼 x, ((‖𝔼 u, f x u‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← h, Finset.expect_comm (univ : Finset U) (univ : Finset X)]
  rw [eq]
  have nneg : 0 ≤ 𝔼 x, ‖𝔼 u, f x u‖ ^ 2 :=
    expect_nonneg (fun _ _ => sq_nonneg _)
  have c : (𝔼 x, ((‖𝔼 u, f x u‖ ^ 2 : ℝ) : ℂ)) =
      ((𝔼 x, ‖𝔼 u, f x u‖ ^ 2 : ℝ) : ℂ) := by
    simp [Fintype.expect_eq_sum_div_card]
  rw [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nneg]

omit [Nonempty X] in
/-- A pivot permutation may depend on the starting point. -/
theorem pivot_permutation {H : Type*} [Fintype H] (e : X → H ≃ H)
    (g b : X → H → ℂ) (c : H → ℂ)
    (he : ∀ x h, g x (e x h) = c h * b x h) :
    (𝔼 x, 𝔼 h, g x h) = 𝔼 x, 𝔼 h, c h * b x h := by
  apply expect_congr rfl
  intro x _
  exact (Fintype.expect_equiv (e x) _ _ fun h => (he x h).symm).symm

/-- X can include both the interval and all auxiliary coordinates.
A denotes the unshifted mean, c the frozen factor and f the
remaining shifted product. The endpoint estimate enters as herr. -/
theorem cauchy_with_error (f : X → U → ℂ) (c : X → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1)
    (A : ℂ) (hA : ‖A‖ ≤ 1) (e : ℝ)
    (herr : ‖A - 𝔼 x, c x * 𝔼 u, f x u‖ ≤ e) :
    ‖A‖ ^ 2 ≤ (𝔼 u, 𝔼 v, ‖𝔼 x, f x u * conj (f x v)‖) + 2*e := by
  let B := 𝔼 x, c x * 𝔼 u, f x u
  have hl : ‖A‖ - ‖B‖ ≤ e := (norm_sub_norm_le A B).trans herr
  have h0 : 0 ≤ e := (norm_nonneg _).trans herr
  have hsq : ‖A‖^2 ≤ ‖B‖^2 + 2 * e := by
    nlinarith [sq_nonneg (‖A‖ - ‖B‖), mul_nonneg (sub_nonneg.mpr hA) h0,
      mul_le_mul_of_nonneg_left hl (norm_nonneg A)]
  apply hsq.trans
  apply add_le_add_left
  calc
    ‖B‖^2 ≤ 𝔼 x, ‖c x * 𝔼 u, f x u‖ ^ 2 := jensen _
    _ ≤ 𝔼 x, ‖𝔼 u, f x u‖ ^ 2 := by
      apply expect_le_expect
      intro x _
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hc x)) 2
    _ = _ := corr f
    _ ≤ _ := (triangle _).trans (expect_le_expect fun _ _ => triangle _)

end Niceness.Audit.Shift
