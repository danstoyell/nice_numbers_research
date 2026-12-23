import NicenessConjectures.Lemmas

/-!
# Two heights from one translation in Section 10

The first identity isolates the linear coefficient of the polynomial in z.
The final theorem takes the two near-integer bounds from extrapolation in n
as hypotheses. It proves the simultaneous arithmetic contradiction under
finite scale inequalities.
-/

namespace Niceness.Audit.JointHeight

noncomputable def phase (B α A₂ A₃ : ℝ) (k₂ k₃ : ℤ) (n : ℝ) : ℝ :=
  α * n + k₂ * n^2 / (B * A₂) + k₃ * n^3 / (B * A₃)

noncomputable def linear (B α A₂ A₃ : ℝ) (k₂ k₃ : ℤ) (n : ℝ) : ℝ :=
  B * α + (2 * (k₂ : ℝ) / A₂) * n + (3 * (k₃ : ℝ) / A₃) * n^2

/-- The same translation detects both frequencies. The coefficients of n
and n² in the linear term in z contain no remaining factor of B. -/
theorem shift_identity {B A₂ A₃ : ℝ} (hB : 0 < B) (h₂ : 0 < A₂) (h₃ : 0 < A₃)
    (α : ℝ) (k₂ k₃ : ℤ) (n z : ℝ) :
    phase B α A₂ A₃ k₂ k₃ (n + B*z) =
      phase B α A₂ A₃ k₂ k₃ n + linear B α A₂ A₃ k₂ k₃ n * z +
      (B * k₂ / A₂ + 3 * B * k₃ * n / A₃) * z^2 + B^2 * k₃ / A₃ * z^3 := by
  unfold phase linear
  field_simp
  ring

/-- An explicit witness that the height of k modulo A is strictly below X. -/
def HeightBelow (A : ℝ) (k : ℤ) (X : ℝ) : Prop :=
  ∃ (d : ℕ) (p : ℤ), 0 < d ∧ max (d : ℝ) |(d : ℝ) * k - p * A| < X

def NearInteger (x ε : ℝ) : Prop := ∃ p : ℤ, |x - p| ≤ ε

theorem height_of_near {A ε X : ℝ} {k : ℤ} {d : ℕ}
    (hA : 0 < A) (hd : 0 < d) (hdX : (d : ℝ) < X)
    (hε : ε * A < X) (h : NearInteger ((d : ℝ) * k / A) ε) :
    HeightBelow A k X := by
  obtain ⟨p, hp⟩ := h
  refine ⟨d, p, hd, max_lt hdX ?_⟩
  have heq : (d : ℝ) * k - p * A = ((d : ℝ) * k / A - p) * A := by
    rw [sub_mul, div_mul_cancel₀ _ hA.ne']
  rw [heq, abs_mul, abs_of_pos hA]
  exact (mul_le_mul_of_nonneg_right hp hA.le).trans_lt hε

/-- Taking Y = X^(1/10), this is the lower bound on the shift length M
after rounding down. -/
theorem shift_length {N B Y : ℝ} (hB : 0 < B) (hY : 0 < Y)
    (hN : 2 * (B^2 * Y) ≤ N) :
    N ≤ 2 * (⌊N / (B^2 * Y)⌋₊ : ℝ) * B^2 * Y := by
  have hpos : 0 < B^2 * Y := by positivity
  have hx := (le_div_iff₀ hpos).mpr hN
  have ht := Nat.lt_floor_add_one (N / (B^2 * Y))
  rw [mul_assoc (2 * _), ← div_le_iff₀ hpos]
  linarith

/-- Here T = N^(j-1), A = A_j, and E is the numerator of the error
after extrapolation. Both factors of B cancel in the height estimate. -/
theorem scaled_error {A B N M T Y E X : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hT : 0 < T) (hE : 0 ≤ E)
    (hsize : A * B^2 ≤ N * T) (hlen : N ≤ 2 * M * B^2 * Y)
    (hsmall : 2 * E * Y < X) :
    E / (M * T) * A < X := by
  have ha : A ≤ 2 * M * Y * T := by
    apply (mul_le_mul_iff_left₀ (show 0 < B^2 by positivity)).mp
    calc
      _ ≤ N * T := hsize
      _ ≤ 2 * M * B^2 * Y * T := mul_le_mul_of_nonneg_right hlen hT.le
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ E * (2 * M * Y * T) := mul_le_mul_of_nonneg_left ha hE
    _ = 2 * E * Y * (M * T) := by ring
    _ < _ := mul_lt_mul_of_pos_right hsmall (by positivity)

/-- Let q be the multiplier found in the z average, r the multiplier
from extrapolation in n. The two height witnesses are 2rq and 3rq.
At least one height must be at least X when X is their maximum. -/
theorem contradiction {B A₂ A₃ N M Y E X : ℝ} {k₂ k₃ : ℤ} {q r : ℕ}
    (hB : 0 < B) (h₂ : 0 < A₂) (h₃ : 0 < A₃) (hN : 0 < N) (hM : 0 < M)
    (hq : 0 < q) (hr : 0 < r) (hE : 0 ≤ E)
    (hsize₂ : A₂ * B^2 ≤ N^2) (hsize₃ : A₃ * B^2 ≤ N^3)
    (hlen : N ≤ 2 * M * B^2 * Y) (hsmall : 2 * E * Y < X)
    (hmult : 3 * (r : ℝ) * q < X)
    (hlin : NearInteger (r * (q * (2 * (k₂ : ℝ) / A₂))) (E / (M * N)))
    (hquad : NearInteger (r * (q * (3 * (k₃ : ℝ) / A₃))) (E / (M * N^2)))
    (hheight : ¬ HeightBelow A₂ k₂ X ∨ ¬ HeightBelow A₃ k₃ X) : False := by
  rcases hheight with h | h
  · apply h
    refine height_of_near (d := 2 * r * q) h₂ (by positivity)
      ?_ (scaled_error hB hM hN hE (by simpa [sq] using hsize₂) hlen hsmall) ?_
    · push_cast
      linarith [show 0 ≤ (r : ℝ) * q by positivity]
    · push_cast
      convert hlin using 1
      ring
  · apply h
    refine height_of_near (d := 3 * r * q) h₃ (by positivity)
      ?_ (scaled_error hB hM (sq_pos_of_pos hN) hE (by ring_nf; exact hsize₃) hlen hsmall) ?_
    · push_cast
      exact hmult
    · push_cast
      convert hquad using 1
      ring

end Niceness.Audit.JointHeight

#print axioms Niceness.Audit.JointHeight.shift_identity
#print axioms Niceness.Audit.JointHeight.shift_length
#print axioms Niceness.Audit.JointHeight.contradiction
