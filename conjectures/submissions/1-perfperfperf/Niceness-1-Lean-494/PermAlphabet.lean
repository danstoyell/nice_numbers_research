import PermGroups
import FrequencySum

/-!
# Finite Fourier estimates on the alphabet

For even bases splitting the alphabet into two translates of length b/2
gives a uniform gap near the origin. Farther away, geometric summation
suffices. Both estimates use explicit constants.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset Real

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x / wave y := by
  rw [wave, mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  rfl

theorem wave_integer (z : ℤ) : wave z = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

theorem wave_mod {x y : ℝ} (z : ℤ) (h : x-y = z) : wave x = wave y := by
  rw [← sub_add_cancel x y, wave_add, h, wave_integer, one_mul]

theorem wave_nat (x : ℝ) (n : ℕ) : wave (x*n) = wave x ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem chord_lower {x : ℝ} (h : |x| ≤ 1/2) : 4*|x| ≤ ‖wave x - 1‖ := by
  have key : |π*x| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos]
  have e := mul_abs_le_abs_sin key
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at e
  rw [wave, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, show 2*π*x/2 = π*x by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem chord_upper (x : ℝ) : ‖wave x - 1‖ ≤ 8*|x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*π*x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*π)] at h
  rw [wave, mul_comm _ Complex.I]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _))

theorem wave_close (x y : ℝ) : ‖wave x - wave y‖ ≤ 8*|x-y| := by
  have h := chord_upper (x-y)
  rw [wave_sub, div_sub_one (unit_ne (wave_norm y)), norm_div, wave_norm, div_one] at h
  exact h

/-- The unnormalized Fourier transform of the ordinary alphabet. -/
def alphabet (b : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range b, wave (x*i)

theorem alphabet_mod (b : ℕ) {x y : ℝ} (z : ℤ) (h : x-y = z) :
    alphabet b x = alphabet b y := by
  simp only [alphabet, wave_nat, wave_mod z h]

theorem alphabet_unit (b : ℕ) (x : ℝ) : ‖alphabet b x‖ ≤ b := by
  simpa only [alphabet, wave_norm, sum_const, card_range, nsmul_eq_mul, mul_one] using
    norm_sum_le (range b) (fun i => wave (x*i))

theorem alphabet_chord (b : ℕ) {x : ℝ} (h : |x| ≤ 1/2) :
    ‖alphabet b x‖ * (4 * |x|) ≤ ‖wave (x*b) - 1‖ := by
  apply (mul_le_mul_of_nonneg_left (chord_lower h) (norm_nonneg (alphabet b x))).trans
  rw [← norm_mul]
  simp only [alphabet, wave_nat, geom_sum_mul]
  exact le_rfl

theorem alphabet_geom (b : ℕ) {x : ℝ} (h : |x| ≤ 1/2) :
    ‖alphabet b x‖ * (4 * |x|) ≤ 2 := by
  refine (alphabet_chord b h).trans ((norm_sub_le _ _).trans ?_)
  rw [wave_norm, norm_one]
  norm_num

/-- A uniform strict gap at all separations used for the dense case. -/
theorem alphabet_gap {b : ℕ} (he : Even b) {x : ℝ} (h : |x| ≤ 1/2)
    (hl : 1/10 ≤ |x| * b) : ‖alphabet b x‖ ≤ 199 / 200 * b := by
  have hp : 0 < |x| := by
    by_contra! hn
    have hz : |x| = 0 := le_antisymm hn (abs_nonneg x)
    rw [hz] at hl
    norm_num at hl
  by_cases hd : 1 ≤ |x| * b
  · apply le_of_mul_le_mul_right _ hp
    nlinarith [alphabet_geom b h]
  obtain ⟨a,rfl⟩ := he
  push_cast at hl hd
  have hi : |x*a| ≤ 1/2 := by rw [abs_mul, Nat.abs_cast]; linarith
  have lo : 1/5 ≤ ‖wave (x*a)-1‖ := by
    refine le_trans ?_ (chord_lower hi)
    rw [abs_mul, Nat.abs_cast]
    linarith
  have e := parallelogram_law_with_norm ℝ (wave (x*a)) 1
  rw [wave_norm, norm_one] at e
  have ha : ‖wave (x*a)+1‖ ≤ 199/100 := by nlinarith
  have block : alphabet (a+a) x = (wave (x*a)+1) * alphabet a x := by
    unfold alphabet
    rw [sum_range_add, add_mul, one_mul, mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add, mul_add, wave_add]
  rw [block, norm_mul, Nat.cast_add]
  exact (mul_le_mul ha (alphabet_unit a x) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Marked places. If the next phase is near an integer, geometric summation
retains the small numerator, including when the denominator is small. -/
theorem alphabet_mark {b : ℕ} {x δ : ℝ} (hp : 0 < δ) (h : |x| ≤ 1/2)
    (hl : 1/2 ≤ |x| * b)
    (ha : 1 ≤ δ * (|x| * b) ∨ ∃ z : ℤ, |x*b-z| ≤ δ) :
    ‖alphabet b x‖ ≤ 4 * δ * b := by
  have pos : 0 < |x| := by
    by_contra! hn
    have hz : |x| = 0 := le_antisymm hn (abs_nonneg x)
    rw [hz] at hl
    norm_num at hl
  apply le_of_mul_le_mul_right _ pos
  rcases ha with hi | ⟨z,hz⟩
  · nlinarith [alphabet_geom b h]
  have hi := wave_close (x*b) z
  rw [wave_integer] at hi
  nlinarith [alphabet_chord b h, mul_le_mul_of_nonneg_left hl hp.le]

end Niceness.Audit.Joint.Perm
