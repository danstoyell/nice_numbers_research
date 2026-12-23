import NicenessConjectures.Lemmas

/-!
# Arithmetic separation after extrapolation in Sections 8 and 9

These are finite inequalities. The Weyl and concentration arguments would
have to produce an integer within the indicated tolerance. We show that
no such integer exists under the displayed scale inequalities.
-/

namespace Niceness.Audit

private theorem int_abs_gap {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

private theorem integer_separation {x δ : ℝ} (hl : δ < |x|) (hu : |x| < 1 / 2) :
    ∀ z : ℤ, δ < |x - (z : ℝ)| := by
  intro z
  by_cases hz : z = 0
  · simpa [hz] using hl
  have ht : |(z : ℝ)| ≤ |x| + |x - (z : ℝ)| := by
    simpa using abs_sub x (x - (z : ℝ))
  linarith [int_abs_gap hz]

/-! ## Section 8. The two possible linear coefficients -/

/-- The linear coefficient in the final summation variable after all
progression coordinates have been evaluated at zero. -/
noncomputable def squarePhase {ι : Type*} (I : Finset ι) (θ e f : ι → ℝ)
    (P P₀ Q : ℝ) (a a' : ℤ) (x d v : ℝ) : ℝ :=
  (2 * (a + a' : ℤ) * x + 2 * a' * v) / Q +
    3 * P * ∑ i ∈ I, θ i * (x + e i * P₀ * d + f i * v) ^ 2

/-- The sparse cubic phases add only a quadratic term on the x-axis. -/
theorem squarePhase_x {ι : Type*} (I : Finset ι) (θ e f : ι → ℝ)
    (P P₀ Q : ℝ) (a a' : ℤ) (x : ℝ) :
    squarePhase I θ e f P P₀ Q a a' x 0 0 =
      (2 * (a + a' : ℤ) / Q) * x + (3 * P * ∑ i ∈ I, θ i) * x ^ 2 := by
  simp only [squarePhase, mul_zero, add_zero, ← Finset.sum_mul]
  ring

/-- On the v-axis the quadratic term can be different but remains homogeneous. -/
theorem squarePhase_v {ι : Type*} (I : Finset ι) (θ e f : ι → ℝ)
    (P P₀ Q : ℝ) (a a' : ℤ) (v : ℝ) :
    squarePhase I θ e f P P₀ Q a a' 0 0 v =
      (2 * (a' : ℝ) / Q) * v + (3 * P * ∑ i ∈ I, θ i * (f i) ^ 2) * v ^ 2 := by
  simp only [squarePhase, mul_zero, zero_add, mul_pow, ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem square_axis_separation {a : ℤ} {q E Q M : ℝ} (ha : a ≠ 0)
    (hq : 1 ≤ q) (hQ : 0 < Q) (hM : 0 < M)
    (hscale : E * Q < 2 * M) (hsmall : 4 * q * |(a : ℝ)| < Q) :
    ∀ z : ℤ, E / M < |2 * q * (a : ℝ) / Q - z| := by
  have hp : 0 < 2 * q := by linarith
  apply integer_separation
  all_goals rw [abs_div, abs_of_pos hQ, abs_mul, abs_of_pos hp]
  · refine lt_of_lt_of_le ((div_lt_div_iff₀ hM hQ).mpr hscale) ?_
    apply div_le_div_of_nonneg_right _ hQ.le
    linarith [mul_le_mul_of_nonneg_left (int_abs_gap ha) hp.le]
  · rw [div_lt_iff₀ hQ]
    linarith

/-- Section 8, both cases. Set E to the final tolerance before extracting a
coefficient, and q to the multiplier supplied by the concentration step. -/
theorem square_frequency_separation {a a' : ℤ} {q E Q P Y : ℝ}
    (hne : a ≠ 0 ∨ a' ≠ 0) (hq : 1 ≤ q) (hQ : 0 < Q) (hP : 0 < P) (hY : 0 < Y)
    (hscaleP : E * Q < 2 * P) (hscaleY : E * Q < 2 * Y)
    (hsmall : 4 * q * (|(a : ℝ)| + |(a' : ℝ)|) < Q) :
    (a + a' ≠ 0 → ∀ z : ℤ, E / P < |2 * q * (a + a' : ℤ) / Q - z|) ∧
    (a + a' = 0 → ∀ z : ℤ, E / Y < |2 * q * (a' : ℝ) / Q - z|) := by
  have hp : 0 ≤ 4 * q := by linarith
  constructor
  · intro h
    apply square_axis_separation h hq hQ hP hscaleP
    rw [Int.cast_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp) hsmall
  · intro h
    apply square_axis_separation (show a' ≠ 0 by omega) hq hQ hY hscaleY
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hp)
      hsmall

/-! ## Section 9. Sparse frequencies and the two strip estimates -/

/-- Every digit denominator divides the top scale U. The sum is still an
integer multiple of 1/U, including for signed and repeated frequencies. -/
theorem sparse_sum_lattice {ι : Type*} (I : Finset ι) (k : ι → ℤ) (D : ι → ℕ)
    {U : ℕ} (hU : 0 < U) (hD : ∀ i ∈ I, D i ∣ U) :
    ∃ z : ℤ, ∑ i ∈ I, (k i : ℝ) / D i = (z : ℝ) / U := by
  refine ⟨∑ i ∈ I, k i * ((U / D i : ℕ) : ℤ), ?_⟩
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Int.cast_mul, Int.cast_natCast]
  have hd := Nat.pos_of_dvd_of_pos (hD i hi) hU
  have hm : (D i : ℝ) * ((U / D i : ℕ) : ℝ) = U := by
    exact_mod_cast Nat.mul_div_cancel' (hD i hi)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = (k i : ℝ) * (D i * ((U / D i : ℕ) : ℝ)) := by rw [hm]
    _ = _ := by ring

/-- The absolute sum bound used when the target is below the nonlinear range. -/
theorem sparse_sum_size {ι : Type*} (I : Finset ι) (k : ι → ℤ) (D : ι → ℕ)
    {K D₀ : ℝ} (hp : 0 < D₀) (hk : ∀ i ∈ I, |(k i : ℝ)| ≤ K)
    (hD : ∀ i ∈ I, D₀ ≤ D i) :
    |∑ i ∈ I, (k i : ℝ) / D i| ≤ I.card * (K / D₀) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_div, Nat.abs_cast]
  exact div_le_div₀ ((abs_nonneg _).trans (hk i hi)) (hk i hi) hp (hD i hi)

/-- In a low strip, size alone keeps the target frequency away from zero. -/
theorem low_strip_gap {a : ℤ} {T Θ : ℝ} (ha : a ≠ 0) (hT : 0 < T)
    (hΘ : |Θ| ≤ 1 / (2 * T)) : 1 / (2 * T) ≤ |(a : ℝ) / T + Θ| := by
  have h : 1 / T ≤ |(a : ℝ) / T| := by
    rw [abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right (int_abs_gap ha) hT.le
  have ht : |(a : ℝ) / T| ≤ |(a : ℝ) / T + Θ| + |Θ| := by
    simpa using abs_sub ((a : ℝ) / T + Θ) Θ
  rw [show (1 : ℝ) / (2 * T) = 1 / T / 2 by ring] at hΘ ⊢
  linarith

/-- In a high strip, T/U is the integer d. A nonzero mode of magnitude
less than d cannot be canceled by any integer multiple of 1/U. -/
theorem high_strip_gap {a : ℤ} {d : ℕ} {T U : ℝ} (ha : a ≠ 0)
    (had : a.natAbs < d) (hT : 0 < T) (hU : 0 < U) (hTU : T = d * U) (z : ℤ) :
    1 / T ≤ |(a : ℝ) / T + (z : ℝ) / U| := by
  have hn : a + (d : ℤ) * z ≠ 0 := by
    intro he
    have hd : (d : ℤ) ∣ a := ⟨-z, by rw [mul_neg]; omega⟩
    exact had.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hd ha)
  have hid : (a : ℝ) / T + (z : ℝ) / U = ((a + (d : ℤ) * z : ℤ) : ℝ) / T := by
    push_cast
    field_simp
    rw [hTU]
    ring
  rw [hid, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (int_abs_gap hn) hT.le

/-- Section 9, common conclusion. In the paper M is N^(j-1), qj is the
positive multiplier times j, and E is the tolerance before extracting the
coefficient. The two alternatives correspond to the low and high strips. -/
theorem strip_frequency_separation {a : ℤ} {qj E P T M Θ : ℝ}
    (ha : a ≠ 0) (hqj : 1 ≤ qj) (hP : 0 < P) (hT : 0 < T) (hM : 0 < M)
    (hscale : 2 * E * T < P * M) (hsmall : 2 * qj * P * (|(a : ℝ)| / T + |Θ|) < 1)
    (hstrip : |Θ| ≤ 1 / (2 * T) ∨
      ∃ (d : ℕ) (U : ℝ) (z : ℤ), a.natAbs < d ∧ 0 < U ∧ T = d * U ∧ Θ = (z : ℝ) / U) :
    ∀ n : ℤ, E / M < |qj * P * ((a : ℝ) / T + Θ) - n| := by
  have hgap : 1 / (2 * T) ≤ |(a : ℝ) / T + Θ| := by
    rcases hstrip with hl | ⟨d, U, z, had, hU, hTU, rfl⟩
    · exact low_strip_gap ha hT hl
    · refine le_trans ?_ (high_strip_gap ha had hT hU hTU z)
      exact one_div_le_one_div_of_le hT (by linarith)
  have hqp : P ≤ qj * P := by simpa using mul_le_mul_of_nonneg_right hqj hP.le
  have hp := hP.trans_le hqp
  apply integer_separation
  all_goals rw [abs_mul, abs_of_pos hp]
  · have h : E / M < P / (2 * T) := by
      rw [div_lt_div_iff₀ hM (by positivity)]
      linarith
    rw [show P / (2 * T) = P * (1 / (2 * T)) by ring] at h
    exact h.trans_le (mul_le_mul hqp hgap (by positivity) hp.le)
  · have hu := abs_add_le ((a : ℝ) / T) Θ
    rw [abs_div, abs_of_pos hT] at hu
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hp.le) ?_
    linarith

end Niceness.Audit
