import UpperMass

/-! # No cancellation in the leading coefficient at a digit boundary -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real
set_option maxRecDepth 4000

variable {R P W c D k : ℕ} {j : ℤ}

def squareRange (R P D : ℕ) : Prop := P ≤ D ∧ D ≤ P * R^220

def cubeRange (R P D : ℕ) : Prop := P ≤ D ∧ D ≤ P^2 * R^240

namespace Cell

theorem harmonic (h : Cell R P W c) (hd : P ≤ D) (hk : k ≤ R) :
    (k:ℝ)/D ≤ (R:ℝ)/P := by
  have pp := h.pp
  exact div_le_div₀ (by positivity) (by exact_mod_cast hk) (by positivity) (by exact_mod_cast hd)

theorem ratio_le (h : Cell R P W c) (hd : P ≤ D) (hk : k ≤ R) :
    (k:ℝ)/D ≤ (R:ℝ)^150/P := by
  refine (h.harmonic hd hk).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact le_self_pow₀ h.r1 (by decide)

theorem sum_hi (h : Cell R P W c) (hd : P ≤ D) (hk : k ≤ R) (hj : |j| ≤ modes R) :
    |freq P c j + k/(D:ℝ)| ≤ cap R P := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤k/(D:ℝ))]
  apply (add_le_add (h.freq_hi hj) (h.ratio_le hd hk)).trans
  rw [←add_div,cap]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←two_mul,show (R:ℝ)^151 = R * (R:ℝ)^150 from pow_succ' _ _]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2≤R by linarith [h.large])

theorem sum_lo (h : Cell R P W c) (hc : R ≤ c) (hd : squareRange R P D)
    (hk : 0 < k) (hkr : k ≤ R) (j : ℤ) :
    1 ≤ |freq P c j + k/(D:ℝ)| * nominal R W := by
  have hp := h.pp
  have dp := hp.trans_le hd.1
  by_cases hj : j = 0
  · subst j
    unfold freq
    rw [Int.cast_zero,mul_zero,zero_div,neg_zero,zero_add,abs_of_nonneg (by positivity),
      div_mul_eq_mul_div,one_le_div (by positivity)]
    have dn : D ≤ nominal R W := by
      rw [← h.scale]
      exact hd.2.trans (Nat.mul_le_mul_left _ (h.grow (by decide)))
    exact_mod_cast dn.trans (Nat.le_mul_of_pos_left _ hk)
  have h1 := h.freq_low hj
  have h2 := h.harmonic hd.1 hkr
  have h3 : 1/(P:ℝ) + R/P ≤ 3*(c:ℝ)/P := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hc,h.r1]
  have h4 : 1/(P:ℝ) ≤ |freq P c j + k/(D:ℝ)| := by
    have hi := abs_sub (freq P c j + k/(D:ℝ)) (k/(D:ℝ))
    rw [add_sub_cancel_right,abs_of_nonneg (by positivity : (0:ℝ) ≤ k/(D:ℝ))] at hi
    linarith
  apply le_trans _ (mul_le_mul h4 (Nat.cast_le (α := ℝ) |>.mpr h.cover)
    (by positivity) (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)]

theorem high_lo (h : Cell R P W c) (hd : cubeRange R P D) (hk : 0 < k) :
    1 ≤ k/(D:ℝ) * (nominal R W:ℝ)^2 := by
  have dp := h.pp.trans_le hd.1
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  have dn : D ≤ (nominal R W)^2 := by
    rw [← h.scale,mul_pow,← pow_mul]
    exact hd.2.trans (Nat.mul_le_mul_left _ (h.grow (by decide)))
  exact_mod_cast dn.trans (Nat.le_mul_of_pos_left _ hk)

end Cell
end Niceness.Audit.Upper
