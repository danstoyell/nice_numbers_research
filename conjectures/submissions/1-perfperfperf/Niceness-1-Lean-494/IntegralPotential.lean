import IntegralCircle

/-!
# A separable majorant for the support function

Each labelled vector gets a quadratic penalty. This permits large individual
coordinates while charging only the sum of their squares. The logarithm of
the sum of the exponential weights majorizes every penalized linear form.
Revealing one variable admits a common affine upper bound with slope chosen
before seeing this variable. This avoids a multivariable Stokes argument.
-/

noncomputable section
namespace Niceness.Audit.Circle

open Finset Real

def gain (z u : ℂ) : ℝ := (z * u).re - ‖u‖

def price (K l : ℝ) (z u : ℂ) : ℝ :=
  l * gain z u - 2 * (l * (K+1))^2 * ‖u‖^2

def slope (K l : ℝ) (u : ℂ) : ℂ := u / ((1 + l * (K+1) * ‖u‖ : ℝ) : ℂ)

theorem scalar_majorant {x t : ℝ} (h : |x| ≤ t) :
    exp (x - 2 * t^2) ≤ 1 + x / (1+t) := by
  have ht := (abs_nonneg x).trans h
  have ⟨hl,hr⟩ := abs_le.mp h
  have ha : 0 < 1+t := by positivity
  have hb : 0 < 1+t+x := by linarith
  rw [show 1 + x / (1+t) = (1+t+x)/(1+t) by rw [add_div, div_self ha.ne']]
  have hp := div_pos hb ha
  apply (le_log_iff_exp_le hp).mp
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [inv_div, show 1 - (1+t)/(1+t+x) = x/(1+t+x) by field_simp; ring, le_div_iff₀ hb]
  have hx := mul_le_mul hr (show t+x ≤ 2*t by linarith) (show 0 ≤ t+x by linarith) ht
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t+x by linarith)]

theorem exp_price_le {K l : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ ≤ K) (u : ℂ) :
    exp (price K l z u) ≤ 1 + l * gain z (slope K l u) := by
  have hK := (norm_nonneg _).trans hz
  have h : |l * gain z u| ≤ l * (K+1) * ‖u‖ := by
    rw [abs_mul, abs_of_pos hl, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    unfold gain
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (norm_nonneg _), add_mul, one_mul]
    exact add_le_add ((Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))) le_rfl
  have hpos : 0 ≤ 1 + l * (K+1) * ‖u‖ := by positivity
  convert scalar_majorant h using 1
  · unfold price
    ring_nf
  · unfold gain slope
    rw [← mul_div_assoc, Complex.div_ofReal_re, norm_div, Complex.norm_of_nonneg hpos,
      ← sub_div, ← mul_div_assoc]

variable {ι : Type*} {U : Finset ι} {l K : ℝ}

theorem gain_sum (z : ℂ) (w : ι → ℝ) (u : ι → ℂ) (hw : ∀ i ∈ U, 0 ≤ w i) :
    ∑ i ∈ U, w i * gain z (u i) ≤ gain z (∑ i ∈ U, (w i : ℂ) * u i) := by
  have hnorm : ‖∑ i ∈ U, (w i : ℂ) * u i‖ ≤ ∑ i ∈ U, w i * ‖u i‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl ?_)
    intro i hi
    rw [norm_mul, Complex.norm_of_nonneg (hw i hi)]
  have hreal : (z * ∑ i ∈ U, (w i : ℂ) * u i).re = ∑ i ∈ U, w i * (z * u i).re := by
    rw [mul_sum]
    change Complex.reCLM (∑ i ∈ U, z * ((w i : ℂ) * u i)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.reCLM_apply, mul_left_comm]
    simp [Complex.mul_re]
  simp only [gain, mul_sub, sum_sub_distrib]
  rw [hreal]
  exact sub_le_sub_left hnorm _

def potential (U : Finset ι) (l : ℝ) (score : ι → ℝ) : ℝ :=
  log (∑ i ∈ U, exp (score i)) / l

theorem potential_ge (hl : 0 < l) (s : ι → ℝ) {j : ι} (hj : j ∈ U) :
    s j / l ≤ potential U l s := by
  apply div_le_div_of_nonneg_right _ hl.le
  have h := single_le_sum (f := fun i => exp (s i)) (fun i _ => (exp_pos _).le) hj
  simpa using log_le_log (exp_pos _) h

/-- The same slope works on the entire disc. -/
theorem potential_step (hl : 0 < l) (hU : U.Nonempty) (s : ι → ℝ) (u : ι → ℂ) (K : ℝ) :
    ∃ F : ℂ, ∀ z : ℂ, ‖z‖ ≤ K →
      potential U l (fun i => s i + price K l z (u i)) ≤ potential U l s + gain z F := by
  let Z := ∑ i ∈ U, exp (s i)
  have hZ : 0 < Z := sum_pos (fun _ _ => exp_pos _) hU
  let w := fun i => exp (s i) / Z
  have hw : ∀ i ∈ U, 0 ≤ w i := fun i _ => (div_pos (exp_pos _) hZ).le
  have hsum : ∑ i ∈ U, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hZ.ne'
  let v := fun i => slope K l (u i)
  let F := ∑ i ∈ U, (w i : ℂ) * v i
  refine ⟨F, ?_⟩
  intro z hz
  let Y := ∑ i ∈ U, exp (s i + price K l z (u i))
  have hY : 0 < Y := sum_pos (fun _ _ => exp_pos _) hU
  have hy : Y / Z ≤ exp (l * gain z F) := by
    calc
      _ = ∑ i ∈ U, w i * exp (price K l z (u i)) := by
        unfold Y w
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        rw [exp_add, div_mul_eq_mul_div]
      _ ≤ ∑ i ∈ U, w i * (1 + l * gain z (v i)) :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (exp_price_le hl hz (u i)) (hw i hi))
      _ = 1 + l * ∑ i ∈ U, w i * gain z (v i) := by
        simp_rw [mul_add, mul_one, mul_left_comm (w _) l]
        rw [sum_add_distrib, hsum, mul_sum]
      _ ≤ 1 + l * gain z F :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (gain_sum z w v hw) hl.le)
      _ ≤ _ := by linarith [add_one_le_exp (l * gain z F)]
  have hy' := log_le_log (div_pos hY hZ) hy
  rw [log_div hY.ne' hZ.ne', log_exp] at hy'
  change log Y / l ≤ log Z / l + gain z F
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  linarith

end Niceness.Audit.Circle
