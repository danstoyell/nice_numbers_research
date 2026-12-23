import BucketDrift
import BucketLift

/-! Moving the nonnegative weighted sum of squares, retaining all lifts. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper
open scoped Classical ComplexConjugate

variable {R P W m d z T : ℕ}

theorem forward (W z : ℕ) (f : ℕ → ℝ) (h : ∀ x, 0 ≤ f x) {B : ℝ}
    (hu : ∀ x, f x ≤ B) :
    ∑ i ∈ range W, f i ≤ ∑ i ∈ range W, f (i+z) + z*B := by
  have e := sum_range_add f z W
  rw [add_comm z W, sum_range_add] at e
  have b := sum_le_sum (s := range z) (fun i _ => hu i)
  rw [sum_const,card_range,nsmul_eq_mul] at b
  simp_rw [add_comm z] at e
  linarith [sum_nonneg (s := range z) (fun i _ => h (W+i))]

theorem shift_weight (h : Cell R P W (m*d)) (rl : 1000 ≤ R)
    (hd : d ≤ R^25) (hz : z ≤ R) (p : ℕ)
    (ha : ∀ i ∈ range W, ∃ a : ℤ, |6*(m:ℝ)*((p+i:ℕ):ℝ)/P-a| ≤ 2/(R:ℝ)^100)
    (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, f i ≤ B) :
    ∑ i ∈ range W, weight R P (m*d) p i * f i ≤
    ∑ i ∈ range W, weight R P (m*d) p i * f (i+z) + 2*W*B/R := by
  let w := weight R P (m*d) p
  have wp : ∀ i, 0 ≤ w i := fun _ => weight_pos _ _ _ _ _
  have wu : ∀ i, w i ≤ modes R := fun _ => cap h.jp _
  have r := h.rp
  have t : (z:ℝ)*((modes R:ℝ)*B) ≤ W*B/R := by
    rw [le_div_iff₀ (by positivity)]
    have u : z*modes R*R ≤ W := by
      unfold modes
      apply (Nat.mul_le_mul_right R (Nat.mul_le_mul_right (R^24) hz)).trans
      rw [show R*R^24*R=R^26 by ring]
      exact (h.grow (by decide : 26≤20000)).trans h.room
    have e : (z:ℝ)*(modes R:ℝ)*R ≤ W := by exact_mod_cast u
    linarith [mul_le_mul_of_nonneg_right e hB]
  have eq (i) (hi : i ∈ range W) :
      w (i+z)*f (i+z) ≤ w i * f (i+z) + 1/(R:ℝ)*B := by
    have u : w (i+z) - w i ≤ 1/(R:ℝ) := (abs_le.mp (drift h rl hd hz p i (ha i hi))).2
    linarith [mul_le_mul_of_nonneg_right u (hn (i+z)),
      mul_le_mul_of_nonneg_left (hb (i+z)) (show (0:ℝ) ≤ 1/R by positivity)]
  apply (forward W z (fun i => w i*f i) (fun i => mul_nonneg (wp i) (hn i))
    (fun i => mul_le_mul (wu i) (hb i) (hn i) (by positivity))).trans
  have u := sum_le_sum eq
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at u
  change _ ≤ (∑ i ∈ range W, w i*f (i+z)) + _
  exact (add_le_add u t).trans_eq (by ring)

end Niceness.Audit.Bucket
