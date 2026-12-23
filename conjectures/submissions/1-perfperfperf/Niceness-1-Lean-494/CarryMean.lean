import CarryTwist

/-! # From two consecutive rows to a large cyclic cube of a twisted digit -/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real Joint
open scoped BigOperators ComplexConjugate

variable {s b : ℕ} [NeZero b] {f g : Fin b → ℂ} {v : State s → ℂ}
  {μ : ℂ} {β δ : ℝ}

theorem twist_step (hf : UnitMask f) (hμ : ‖μ‖ = 1) (h : Step f μ δ) (β : ℝ) :
    𝔼 x, ‖diff 1 (twist β f) x - conj (μ * wave β)‖ ≤ δ + 2/b := by
  have he (x : Fin b) :
      ‖diff 1 (twist β f) x - conj (μ * wave β)‖ ≤ ‖ratio f x - μ‖ +
      if x = last b then 2 else 0 := by
    split
    · apply (norm_sub_le _ _).trans
      rw [diff_unit (twist_unit hf β), RCLike.norm_conj, norm_mul, hμ, wave_norm]
      linarith [norm_nonneg (ratio f x-μ)]
    · rename_i hx
      have hl : x.val + 1 < b := by
        have hw : x.val ≠ b-1 := fun he => hx (Fin.ext he)
        omega
      have hv : (x+1).val = x.val+1 := Fin.val_add_one_of_lt' hl
      have ht : diff 1 (twist β f) x = conj (ratio f x * wave β) := by
        rw [diff, ratio, twist, twist, hv, Nat.cast_add, Nat.cast_one, mul_add, mul_one, wave_add]
        simp only [map_mul, starRingEnd_self_apply]
        have hw := cancel (wave_norm (β*x.val))
        linear_combination f x * conj (f (x+1)) * conj (wave β) * hw
      rw [ht, ← map_sub, RCLike.norm_conj, ← sub_mul, norm_mul, wave_norm, mul_one, add_zero]
  have ht := expect_le_expect (s := univ) (fun x _ => he x)
  rw [expect_add_distrib, last_mass] at ht
  exact ht.trans (add_le_add h le_rfl)

theorem mean_zero (f : Fin b → ℂ) (s : ℕ) :
    (𝔼 w : Draw s b, one f 0 w) = Dual.cubeMean s f := by
  rw [← univ_product_univ, expect_product, Dual.cubeMean]
  simp only [one_zero]

theorem mean_cost (hf : UnitMask f) (hs : 0 < s) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : 1 - ‖Dual.cubeMean s f‖ ≤ σ^2/2) : cost s f ≤ σ := by
  have hreal : (Dual.cubeMean s f).re = ‖Dual.cubeMean s f‖ := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have he : Dual.cubeMean (n+1) f = ((Dual.cubePower (n+1) f : ℝ) : ℂ) := by
      rw [Dual.cubePower, Dual.cubeMean_succ, Complex.re_expect]
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_re, Complex.ofReal_sum,
        Complex.ofReal_div, Complex.ofReal_natCast]
    rw [he, Complex.ofReal_re, Complex.norm_of_nonneg (Dual.cubePower_nonneg (by omega) _)]
  have he : cost s f = 𝔼 w : Draw s b, ‖1-one f 0 w‖ := by
    rw [cost_formula, ← univ_product_univ, expect_product]
    simp only [one_zero]
  have hsq (w : Draw s b) : ‖1-one f 0 w‖^2 = 2-2*(one f 0 w).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, one_norm hf, one_mul, Complex.conj_re]
    ring
  rw [he]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hσ
  apply (Circle.mean_sq _).trans
  simp_rw [hsq]
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect, ← Complex.re_expect, mean_zero, hreal]
  linarith

def mass (s : ℕ) : ℝ := (2:ℝ)^s*s

theorem response_error (hs : 2 ≤ s) (hf : UnitMask f) (hg : UnitMask g)
    (hv : Cap v) (hμ : ‖μ‖ = 1) (hstep : Step g μ δ) (hδ : 0 ≤ δ)
    (hβ : wave (-(β*b)) = μ) :
    ‖op f (op g v) 0 - Dual.cubeMean s (twist β f) * op g v 0‖ ≤
      mass s * (2/b + δ) := by
  rw [op, ← mean_zero, expect_mul, ← expect_sub_distrib]
  apply (Circle.norm_average _).trans
  apply expect_le univ_nonempty
  intro w _
  rw [twist_one hs f hβ, mul_assoc (one f _ _), ← mul_sub, norm_mul, one_norm hf, one_mul]
  have hl := next_legal (NeZero.pos b) w legal_zero
  apply (scale_response hg hv hμ hstep hl).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold mass
  exact_mod_cast size_bound hl

theorem response_mean (hs : 2 ≤ s) (hf : UnitMask f) (hg : UnitMask g)
    (hv : Cap v) (hμ : ‖μ‖ = 1) (hstep : Step g μ δ) (hδ : 0 ≤ δ)
    (hβ : wave (-(β*b)) = μ) :
    1 - ‖Dual.cubeMean s (twist β f)‖ ≤
      1 - ‖op f (op g v) 0‖ + mass s * (2/b + δ) := by
  have hb := norm_sub_norm_le (op f (op g v) 0) (Dual.cubeMean s (twist β f) * op g v 0)
  have ha := hb.trans (response_error hs hf hg hv hμ hstep hδ hβ)
  rw [norm_mul] at ha
  have hc := op_cap (f := g) (fun i => (hg i).le) hv 0 legal_zero
  linarith [mul_le_of_le_one_right (norm_nonneg (Dual.cubeMean s (twist β f))) hc]

end Niceness.Audit.Carry
