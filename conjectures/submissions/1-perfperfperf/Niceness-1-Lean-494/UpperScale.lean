import AuxDistribution

/-!
# Parameters for the weighted cell estimates

W is the cell length and P is the base period. In the interval estimates
use a larger nominal length than the summation interval. This keeps even
the smallest leading coefficient in range for a cubic window near the
upper edge, and still absorbs all frequencies of the Fejér weight.
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option exponentiation.threshold 32768
set_option maxRecDepth 4000

structure Cell (R P W c : ℕ) : Prop where
  large : 32 ≤ R
  room : R^20000 ≤ W
  base : P = R^210 * W
  cp : 0 < c
  high : c ≤ R^125

def nominal (R W : ℕ) := R^700 * W
def accuracy (R : ℕ) := R^800
def modes (R : ℕ) := R^24
def cap (R P : ℕ) := (R:ℝ)^151/P

variable {R P W c : ℕ}
namespace Cell

theorem rp (h : Cell R P W c) : 0 < R := by linarith [h.large]
theorem wp (h : Cell R P W c) : 0 < W := lt_of_lt_of_le (pow_pos h.rp _) h.room
theorem pp (h : Cell R P W c) : 0 < P := by rw [h.base];exact Nat.mul_pos (pow_pos h.rp _) h.wp
theorem jp (h : Cell R P W c) : 0 < modes R := pow_pos h.rp _

theorem grow (h : Cell R P W c) {i j : ℕ} (hi : i ≤ j) : R^i ≤ R^j :=
  Nat.pow_le_pow_right h.rp hi

theorem grow' (h : Cell R P W c) {i j : ℕ} (hi : i ≤ j) : (R:ℝ)^i ≤ (R:ℝ)^j := by
  exact_mod_cast h.grow hi

theorem r1 (h : Cell R P W c) : (1:ℝ) ≤ R := by exact_mod_cast h.rp

theorem plarge (h : Cell R P W c) : R^20000 ≤ P := by
  rw [h.base]
  exact h.room.trans (Nat.le_mul_of_pos_left _ (pow_pos h.rp _))

theorem scale (h : Cell R P W c) : P * R^490 = nominal R W := by
  rw [h.base, mul_right_comm,← pow_add]
  rfl

theorem cover (h : Cell R P W c) : P ≤ nominal R W := by
  rw [← h.scale]
  exact Nat.le_mul_of_pos_right _ (pow_pos h.rp _)

theorem width_ok (h : Cell R P W c) : W ≤ nominal R W :=
  Nat.le_mul_of_pos_left _ (pow_pos h.rp _)

theorem accuracy_ok (h : Cell R P W c) : 12 ≤ accuracy R :=
  (show 12 ≤ R by linarith [h.large]).trans (Nat.le_self_pow (by decide) _)

theorem length_ok (h : Cell R P W c) : (accuracy R)^16 ≤ nominal R W := by
  unfold accuracy
  rw [← pow_mul]
  exact (h.grow (by decide : 800*16 ≤ 20000)).trans (h.room.trans h.width_ok)

theorem cap_high (h : Cell R P W c) : 24 * cap R P * (accuracy R:ℝ)^14 ≤ 1 := by
  have pp := h.pp
  rw [cap,← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity),accuracy,
    Nat.cast_pow,← pow_mul,mul_assoc,← pow_add]
  have hu : 24 * R^(151+800*14) ≤ P := by
    apply le_trans _ h.plarge
    have ha : 24 ≤ R := by linarith [h.large]
    exact (Nat.mul_le_mul_right _ ha).trans (by rw [← pow_succ'];exact h.grow (by decide))
  exact_mod_cast hu

theorem cap_square (h : Cell R P W c) : 12 * cap R P * (accuracy R:ℝ)^10 ≤ 1 := by
  have ht : 1 ≤ (accuracy R:ℝ) := by exact_mod_cast (show 1 ≤ accuracy R by linarith [h.accuracy_ok])
  have ha : 0 ≤ cap R P := by unfold cap; positivity
  apply le_trans _ h.cap_high
  gcongr <;> norm_num

theorem cost_ok (h : Cell R P W c) :
    (modes R:ℝ) * (11 * nominal R W / (accuracy R:ℝ)) ≤ (W:ℝ) / (R:ℝ)^2 := by
  have rp := h.rp
  have hz : 11*R^(24+700+2) ≤ R^800 := by
    have ha : 11 ≤ R := by linarith [h.large]
    exact (Nat.mul_le_mul_right _ ha).trans (by rw [← pow_succ'];exact h.grow (by decide))
  rw [modes,nominal,accuracy]
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hz' : 11*(R:ℝ)^(24+700+2) ≤ (R:ℝ)^800 := by exact_mod_cast hz
  rw [pow_add,pow_add] at hz'
  apply le_trans _ (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α:=ℝ) W))
  have e (a b c d : ℝ) : a * (11 * (b*c)) * d = c * (11 * (a*b*d)) := by ring
  exact (e _ _ _ _).le

end Cell
end Niceness.Audit.Upper
