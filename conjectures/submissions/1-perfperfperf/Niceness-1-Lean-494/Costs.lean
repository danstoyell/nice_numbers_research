import NicenessConjectures.Lemmas

/-!
# Quantitative costs in Sections 8 and 9

The sparse Fourier cost only needs a lower bound on log R. The final
estimate starts from the integrated inequality in Section 9, leaving the
analytic proof of that inequality separate.
-/

noncomputable section
namespace Niceness.Audit.Costs

open Real

/-- Write L as x times the least allowed value. Increasing L beyond that
value adds only log x to the logarithm of the cost per copy. -/
private theorem log_per_copy {C b L r : ℝ} (hC : 0 < C) (hr : 0 < r) (hb : 0 < b)
    (hCr : C*r ≤ b) (hl : 1 ≤ log b) (hL : r*b*log b ≤ L) :
    log (C*b*L) ≤ 5 * log b * (L / (r*b*log b)) := by
  have hl' : 0 < log b := by linarith
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  let x := L / (r*b*log b)
  have hx : 1 ≤ x := (one_le_div (by positivity : 0 < r*b*log b)).mpr hL
  have hx' : 0 < x := by linarith
  have h₀ : log b ≤ b := by linarith [log_le_sub_one_of_pos hb]
  have hbase : C*b*L ≤ b^4 * x := by
    calc
      _ = (C*r)*b^2*log b*x := by unfold x; field_simp
      _ ≤ b*b^2*b*x := by gcongr
      _ = _ := by ring
  calc
    _ ≤ log (b^4*x) := log_le_log (by positivity) hbase
    _ = 4*log b + log x := by rw [log_mul (by positivity) hx'.ne', log_pow]; norm_num
    _ ≤ 5*log b*x := by
      nlinarith [log_le_sub_one_of_pos hx', mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]

/-- The density is independent of the coefficient bound C. This is used
before choosing the approximation accuracy in the induction. -/
def sparseDensity (c r : ℝ) (s : ℕ) : ℝ := c*r / (80 * (2 : ℝ)^s)

theorem sparse_fourier_bound {C c r b R m : ℝ} (s : ℕ)
    (hC : 0 < C) (hr : 0 < r) (hb : 0 < b) (hCr : C*r ≤ b) (hl : 1 ≤ log b)
    (hR : 0 < R) (hscale : r*b*log b ≤ log R)
    (hm : 0 ≤ m) (hcount : m ≤ 4 * (2 : ℝ)^s * sparseDensity c r s * b) :
    (C*b*log R)^m ≤ R^(c/4) := by
  have hl' : 0 < log b := by linarith
  have hlogR : 0 < log R := lt_of_lt_of_le (by positivity) hscale
  rw [rpow_def_of_pos (by positivity : 0 < C*b*log R), rpow_def_of_pos hR, exp_le_exp]
  calc
    _ ≤ 5 * log b * (log R / (r*b*log b)) * m :=
      mul_le_mul_of_nonneg_right (log_per_copy hC hr hb hCr hl hscale) hm
    _ ≤ 5 * log b * (log R / (r*b*log b)) * (4 * (2:ℝ)^s * sparseDensity c r s * b) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by unfold sparseDensity; field_simp; ring

/-- The sparse threshold can be chosen before the constant C in the
per-digit Fourier bound. The number m counts all copies together. -/
theorem sparse_fourier_cost {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (s : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ C : ℝ, 0 < C → ∃ B : ℕ, ∀ b ≥ B, ∀ R : ℝ, 0 < R →
      r * b * log b ≤ log R → ∀ m : ℕ, (m : ℝ) ≤ 4 * (2 : ℝ)^s * ν * b →
        (C * b * log R)^m ≤ R^(c/4) := by
  refine ⟨sparseDensity c r s, by unfold sparseDensity; positivity, ?_⟩
  intro C hC
  obtain ⟨B, hB⟩ := exists_nat_gt (max (C*r) (exp 1))
  refine ⟨B, ?_⟩
  intro b hb R hR hscale m hm
  have hbig : max (C*r) (exp 1) ≤ (b : ℝ) := hB.le.trans (by exact_mod_cast hb)
  have ⟨h₁, h₂⟩ := max_le_iff.mp hbig
  have hp := (exp_pos 1).trans_le h₂
  have hl := (le_log_iff_exp_le hp).mpr h₂
  rw [← Real.rpow_natCast]
  exact sparse_fourier_bound s hC hr hp h₁ hl hR hscale (by positivity) hm

/-- The right side of the integrated bound, including the fixed roots.
V stands for the Gowers norm of the target word. -/
def envelope (s : ℕ) (C₁ c₁ A b R V : ℝ) : ℝ :=
  exp (C₁*b) * (R^(-c₁) + exp (-A*b) + exp (-A*b)^(-(s:ℝ)/2) * V^(2^s : ℕ)) ^
    (1 / (2 : ℝ)^(s+2))

theorem carry_term {s : ℕ} {κ η A b V : ℝ} (hb : 0 ≤ b) (hη : 0 < η)
    (hdecay : (1+(s:ℝ)/2)*A ≤ (2 : ℝ)^s*κ*log (1/η))
    (hV : 0 ≤ V) (hword : V ≤ η^(κ*b)) :
    exp (-A*b)^(-(s:ℝ)/2) * V^(2^s : ℕ) ≤ exp (-A*b) := by
  have hv : V^(2^s : ℕ) ≤ exp (-((2 : ℝ)^s*κ*log (1/η))*b) := by
    calc
      _ ≤ (η^(κ*b))^(2^s : ℕ) := pow_le_pow_left₀ hV hword _
      _ = _ := by
        rw [rpow_def_of_pos hη, ← exp_nat_mul, one_div, log_inv]
        push_cast
        congr 1
        ring
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ exp (-A*b)^(-(s:ℝ)/2))).trans ?_
  rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hdecay hb]

/-- Once the three summands are at most exp(−Ab), the constant loss
and all (s+2) square roots fit in the prescribed exponent. -/
theorem final_cancellation {s : ℕ} {κ η A b R V C C₁ c₁ : ℝ}
    (hb : 1 ≤ b) (hR : 0 < R) (hscale : A*b ≤ c₁*log R)
    (hA : (2 : ℝ)^(s+2)*(C+C₁+2) ≤ A)
    (hη : 0 < η) (hdecay : (1+(s:ℝ)/2)*A ≤ (2 : ℝ)^s*κ*log (1/η))
    (hV : 0 ≤ V) (hword : V ≤ η^(κ*b)) :
    envelope s C₁ c₁ A b R V ≤ exp (-C*b) := by
  have hb₀ : 0 ≤ b := by linarith
  have h₁ : R^(-c₁) ≤ exp (-A*b) := by
    rw [rpow_def_of_pos hR, exp_le_exp]
    linarith
  have h₃ := carry_term hb₀ hη hdecay hV hword
  have hsum : R^(-c₁) + exp (-A*b) + exp (-A*b)^(-(s:ℝ)/2) * V^(2^s : ℕ) ≤
      exp ((2-A)*b) := by
    calc
      _ ≤ 3 * exp (-A*b) := by linarith only [h₁, h₃]
      _ ≤ exp (2*b) * exp (-A*b) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*b)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hd : (1 : ℝ) ≤ (2 : ℝ)^(s+2) := one_le_pow₀ (by norm_num)
  have hrate : C₁ + (2-A) / (2 : ℝ)^(s+2) ≤ -C := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith
  unfold envelope
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hsum (by positivity))
    (exp_pos (C₁*b)).le).trans ?_
  rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_add, exp_le_exp]
  convert mul_le_mul_of_nonneg_right hrate hb₀ using 1
  ring

/-- Choose both constants independently of the scale, the scale exponent
and the number of positions. -/
theorem cancellation_parameters (s : ℕ) {C C₁ κ : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hκ : 0 < κ) :
    ∃ A : ℝ, (2:ℝ)^(s+2)*(C+C₁+2) < A ∧
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1+(s:ℝ)/2)*A < (2:ℝ)^s*κ*log (1/η) := by
  let A := (2:ℝ)^(s+2)*(C+C₁+2)+1
  have hA : (2:ℝ)^(s+2)*(C+C₁+2) < A := by unfold A; linarith
  have hAp : 0 < A := by unfold A; positivity
  let L := ((1+(s:ℝ)/2)*A + 1) / ((2:ℝ)^s * κ)
  have hL : 0 < L := by unfold L; positivity
  let η := exp (-L)
  have hη : 0 < η := exp_pos _
  have hη' : η < 1 := exp_lt_one_iff.mpr (by linarith)
  have hdecay : (1+(s:ℝ)/2)*A < (2:ℝ)^s*κ*log (1/η) := by
    unfold η
    rw [one_div, log_inv, log_exp, neg_neg]
    unfold L
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  exact ⟨A,hA,η,hη,hη',hdecay⟩

/-- The same bound works for every admissible scale R and every number n
of designated positions at that base. -/
theorem cancellation_eventually (s : ℕ) {C C₁ c₁ κ r : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁) (hκ : 0 < κ) (hr : 0 < r) :
    ∃ A : ℝ, (2:ℝ)^(s+2)*(C+C₁+2) < A ∧
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1+(s:ℝ)/2)*A < (2:ℝ)^s*κ*log (1/η) ∧
    ∃ B : ℕ, ∀ b ≥ B, ∀ R : ℝ, 0 < R → r*b*log b ≤ log R →
      ∀ n : ℕ, κ*b ≤ n → ∀ V : ℝ, 0 ≤ V → V ≤ η^n →
        envelope s C₁ c₁ A b R V ≤ exp (-C*b) := by
  obtain ⟨A,hA,η,hη,hη',hdecay⟩ := cancellation_parameters s hC hC₁ hκ
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (A/(c₁*r)))
  refine ⟨A,hA,η,hη,hη',hdecay,max N 1,?_⟩
  intro b hb R hR hscale n hn V hV hword
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0:ℝ) < b := by linarith
  have hlog : A/(c₁*r) ≤ log b :=
    (le_log_iff_exp_le hb0).mpr (hN.le.trans (by exact_mod_cast (show N ≤ b by omega)))
  have hc := (div_le_iff₀ (by positivity : 0 < c₁*r)).mp hlog
  have hsize : A*b ≤ c₁*log R := by
    linarith only [mul_le_mul_of_nonneg_right hc hb0.le, mul_le_mul_of_nonneg_left hscale hc₁.le]
  apply final_cancellation hb1 hR hsize hA.le hη hdecay.le hV
  refine hword.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hη hη'.le hn

open Filter

/-- The last paragraph of the error accounting, assuming only divergence of
log R / b. This allows the integrated estimate and the word estimate to have
their own thresholds depending on the chosen constants. -/
theorem cancellation_of_growth (s : ℕ) {C C₁ c₁ κ : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁) (hκ : 0 < κ)
    (R V E : ℕ → ℝ) (n : ℕ → ℕ)
    (hR : ∀ᶠ b in atTop, 0 < R b)
    (hgrowth : Tendsto (fun b : ℕ => log (R b) / b) atTop atTop)
    (hcount : ∀ᶠ b in atTop, κ * b ≤ n b)
    (hword : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ b in atTop, 0 ≤ V b ∧ V b ≤ η^(n b))
    (hbound : ∀ A : ℝ, 0 < A → ∀ᶠ b in atTop,
      E b ≤ envelope s C₁ c₁ A b (R b) (V b)) :
    ∀ᶠ b in atTop, E b ≤ exp (-C*b) := by
  obtain ⟨A,hA,η,hη,hη',hdecay⟩ := cancellation_parameters s hC hC₁ hκ
  have hAp : 0 < A := lt_trans (by positivity) hA
  filter_upwards [eventually_ge_atTop 1, hR, hgrowth.eventually (eventually_ge_atTop (A/c₁)),
    hcount, hword η hη hη', hbound A hAp] with b hb hRb hsize hn hV hE
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  have hscale : A*b ≤ c₁*log (R b) := by
    have h := (div_le_div_iff₀ hc₁ hb₀).mp hsize
    linarith
  refine hE.trans (final_cancellation hb₁ hRb hscale hA.le hη hdecay.le hV.1 (hV.2.trans ?_))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hη hη'.le hn

end Niceness.Audit.Costs
