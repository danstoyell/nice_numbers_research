import Separation

/-!
# The two cubic coefficients in Section 8

After extrapolation sets every progression coordinate to zero, the coefficient
of z is a quadratic polynomial in x, d and v. The two identities below isolate
its pure x² and mixed xv terms. The separation result checks the arithmetic
contradiction under explicit finite scale and sparse mass bounds.
-/

namespace Niceness.Audit

/-- The cubic version of the polynomial B₀. Indexing the sum by a finite set
allows distinct indices to carry the same frequency or the same shifts. -/
noncomputable def cubePhase {ι : Type*} (I : Finset ι) (θ e f : ι → ℝ)
    (P P₀ Q : ℝ) (a a' : ℤ) (x d v : ℝ) : ℝ :=
  3 * ((a : ℝ) * x ^ 2 + (a' : ℝ) * (x + v) ^ 2) / Q +
    3 * P * ∑ i ∈ I, θ i * (x + e i * P₀ * d + f i * v) ^ 2

/-- Restricting to the x-axis extracts the coefficient of x². -/
theorem cubePhase_x {ι : Type*} (I : Finset ι) (θ e f : ι → ℝ)
    (P P₀ Q : ℝ) (a a' : ℤ) (x : ℝ) :
    cubePhase I θ e f P P₀ Q a a' x 0 0 =
      3 * (((a + a' : ℤ) : ℝ) / Q + P * ∑ i ∈ I, θ i) * x ^ 2 := by
  simp only [cubePhase, mul_zero, add_zero, ← Finset.sum_mul, Int.cast_add]
  ring

/-- The mixed difference removes both pure squares and all terms involving d.
This extracts the coefficient at scale P Y even when a + a' vanishes. -/
theorem cubePhase_xv {ι : Type*} (I : Finset ι) (θ e f : ι → ℝ)
    (P P₀ Q : ℝ) (a a' : ℤ) (x d v : ℝ) :
    cubePhase I θ e f P P₀ Q a a' x d v - cubePhase I θ e f P P₀ Q a a' 0 d v -
      cubePhase I θ e f P P₀ Q a a' x d 0 + cubePhase I θ e f P P₀ Q a a' 0 d 0 =
      6 * ((a' : ℝ) / Q + P * ∑ i ∈ I, f i * θ i) * x * v := by
  have hs :
      (∑ i ∈ I, θ i * (x + e i * P₀ * d + f i * v) ^ 2) -
      (∑ i ∈ I, θ i * (0 + e i * P₀ * d + f i * v) ^ 2) -
      (∑ i ∈ I, θ i * (x + e i * P₀ * d + f i * 0) ^ 2) +
      (∑ i ∈ I, θ i * (0 + e i * P₀ * d + f i * 0) ^ 2) =
      (∑ i ∈ I, f i * θ i) * (2 * x * v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold cubePhase
  linear_combination 3 * P * hs

/-- Section 8 gives a sparse mass bound R⁴/P² and Q ≤ P/R¹⁰⁰⁰.
Only the weaker inequality 2 R⁴ Q ≤ P is needed for either perturbation. -/
theorem cube_sparse_bound {ι : Type*} {I : Finset ι} {θ f : ι → ℝ}
    {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hgap : 2 * R ^ 4 * Q ≤ P) (hθ : ∑ i ∈ I, |θ i| ≤ R ^ 4 / P ^ 2)
    (hf : ∀ i ∈ I, |f i| ≤ 1) :
    |P * ∑ i ∈ I, θ i| ≤ 1 / (2 * Q) ∧
      |P * ∑ i ∈ I, f i * θ i| ≤ 1 / (2 * Q) := by
  have hmass : P * (∑ i ∈ I, |θ i|) ≤ 1 / (2 * Q) := by
    refine (mul_le_mul_of_nonneg_left hθ hP.le).trans ?_
    field_simp
    linarith
  have hw : ∑ i ∈ I, |f i * θ i| ≤ ∑ i ∈ I, |θ i| := by
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf i hi)
  simp only [abs_mul, abs_of_pos hP]
  exact ⟨(mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hP.le).trans hmass,
    (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hw) hP.le).trans hmass⟩

private theorem cube_axis_gap {a : ℤ} {j q E Q M A Θ : ℝ}
    (ha : a ≠ 0) (haA : |(a : ℝ)| ≤ A) (hj : 1 ≤ j) (hjq : j ≤ 6 * q)
    (hQ : 0 < Q) (hM : 0 < M) (hscale : 2 * E * Q < M)
    (hsmall : 12 * q * (A / Q + 1 / (2 * Q)) < 1) (hΘ : |Θ| ≤ 1 / (2 * Q)) :
    ∀ n : ℤ, E / M < |j * ((a : ℝ) / Q + Θ) - n| := by
  have hb : 2 * j * (|(a : ℝ)| / Q + |Θ|) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul (show 2 * j ≤ 12 * q by linarith)
      (add_le_add (div_le_div_of_nonneg_right haA hQ.le) hΘ)
      (by positivity) (by linarith)) hsmall
  simpa only [mul_one] using
    (strip_frequency_separation (P := 1) (qj := j) (E := E) (Θ := Θ)
      ha hj (by norm_num) hQ hM (by simpa using hscale)
      (by simpa using hb) (Or.inl hΘ))

/-- Under the two extrapolation tolerances, one of the displayed integral
approximations is impossible. The second case uses the mixed coefficient,
with an x interval of length P and a v interval of length Y. -/
theorem cube_frequency_separation {ι : Type*} {I : Finset ι} {θ f : ι → ℝ}
    {a a' : ℤ} {q E Q P Y R : ℝ}
    (hne : a ≠ 0 ∨ a' ≠ 0) (hq : 1 ≤ q) (hQ : 0 < Q) (hP : 0 < P) (hY : 0 < Y)
    (hgap : 2 * R ^ 4 * Q ≤ P) (hθ : ∑ i ∈ I, |θ i| ≤ R ^ 4 / P ^ 2)
    (hf : ∀ i ∈ I, |f i| ≤ 1)
    (hscaleX : 2 * E * Q < P ^ 2) (hscaleXV : 2 * E * Q < P * Y)
    (hsmall : 12 * q * ((|(a : ℝ)| + |(a' : ℝ)|) / Q + 1 / (2 * Q)) < 1) :
    (a + a' ≠ 0 → ∀ n : ℤ, E / P ^ 2 <
      |3 * q * (((a + a' : ℤ) : ℝ) / Q + P * ∑ i ∈ I, θ i) - n|) ∧
    (a + a' = 0 → ∀ n : ℤ, E / (P * Y) <
      |6 * q * ((a' : ℝ) / Q + P * ∑ i ∈ I, f i * θ i) - n|) := by
  obtain ⟨hx, hxv⟩ := cube_sparse_bound hP hQ hgap hθ hf
  constructor
  · intro ha
    exact cube_axis_gap ha (by rw [Int.cast_add]; exact abs_add_le _ _)
      (j := 3 * q) (by linarith) (by linarith) hQ (by positivity) hscaleX hsmall hx
  · intro ha
    exact cube_axis_gap (show a' ≠ 0 by omega) (le_add_of_nonneg_left (abs_nonneg _))
      (j := 6 * q) (by linarith) le_rfl hQ (by positivity) hscaleXV hsmall hxv

/-- Apply the separation directly to evaluations of B₀. Any two integers
purporting to approximate the two scaled coefficients give a contradiction. -/
theorem cubePhase_contradiction {ι : Type*} {I : Finset ι} {θ e f : ι → ℝ}
    {a a' n m : ℤ} {q E Q P P₀ Y R d : ℝ}
    (hne : a ≠ 0 ∨ a' ≠ 0) (hq : 1 ≤ q) (hQ : 0 < Q) (hP : 0 < P) (hY : 0 < Y)
    (hgap : 2 * R ^ 4 * Q ≤ P) (hθ : ∑ i ∈ I, |θ i| ≤ R ^ 4 / P ^ 2)
    (hf : ∀ i ∈ I, |f i| ≤ 1)
    (hscaleX : 2 * E * Q < P ^ 2) (hscaleXV : 2 * E * Q < P * Y)
    (hsmall : 12 * q * ((|(a : ℝ)| + |(a' : ℝ)|) / Q + 1 / (2 * Q)) < 1)
    (hx : |q * cubePhase I θ e f P P₀ Q a a' 1 0 0 - n| ≤ E / P ^ 2)
    (hxv : |q * (cubePhase I θ e f P P₀ Q a a' 1 d 1 -
      cubePhase I θ e f P P₀ Q a a' 0 d 1 - cubePhase I θ e f P P₀ Q a a' 1 d 0 +
      cubePhase I θ e f P P₀ Q a a' 0 d 0) - m| ≤ E / (P * Y)) : False := by
  obtain ⟨h₁, h₂⟩ := cube_frequency_separation hne hq hQ hP hY hgap hθ hf
    hscaleX hscaleXV hsmall
  by_cases h : a + a' = 0
  · simp only [cubePhase_xv, mul_one] at hxv
    rw [← mul_assoc, mul_comm q (6 : ℝ)] at hxv
    exact (h₂ h m).not_ge hxv
  · simp only [cubePhase_x, one_pow, mul_one] at hx
    rw [← mul_assoc, mul_comm q (3 : ℝ)] at hx
    exact (h₁ h n).not_ge hx

end Niceness.Audit
