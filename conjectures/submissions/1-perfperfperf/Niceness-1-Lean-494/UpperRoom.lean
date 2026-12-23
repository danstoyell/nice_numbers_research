import UpperBand
import UpperDigit

/-! # Uniform ranges for the two lifts and Taylor remainders -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 4000
set_option exponentiation.threshold 32768

variable {R P W c S D : ℕ} {τ : ℝ}

def total (P R : ℕ) : ℝ := P*(R:ℝ)^20
def reach (R : ℕ) : ℝ := (R:ℝ)^148

namespace Cell

theorem small (h : Cell R P W c) {j : ℕ} (hj : j ≤ 20000) : (R:ℝ)^j ≤ P :=
  by exact_mod_cast (h.grow hj).trans h.plarge

theorem short (h : Cell R P W c) : (R:ℝ) ≤ reach R :=
  le_self_pow₀ h.r1 (by decide)

theorem reach_le (h : Cell R P W c) : reach R ≤ total P R :=
  (h.small (by decide : 148 ≤ 20000)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.r1))

theorem jump (h : Cell R P W c) : |((R^23*c:ℕ):ℝ)| ≤ reach R := by
  rw [Nat.abs_cast,reach]
  exact_mod_cast (Nat.mul_le_mul_left (R^23) h.high).trans_eq (pow_add R 23 125).symm

theorem lift (_h : Cell R P W c) {x i : ℕ} (hx : x < P) (hi : i < R^20) :
    |(UpperSlope.lift P x i:ℝ)| ≤ total P R := by
  have he : x + P*i ≤ P*R^20 := by
    apply le_trans _ (Nat.mul_le_mul_left P (show i+1 ≤ R^20 from hi))
    rw [Nat.mul_succ]
    omega
  rw [UpperSlope.lift, ← Int.natCast_mul,← Int.natCast_add,Int.cast_natCast,Nat.abs_cast,total]
  exact_mod_cast he

theorem tau_lo (h : Cell R P W c) (hs : 32 ≤ S) (hr : S^1000 ≤ R) (ht : 1/(S:ℝ) ≤ τ) :
    8/(R:ℝ) ≤ τ := by
  have rp := h.rp
  have sp : 0 < S := by omega
  apply le_trans _ ht
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hl : 8*S ≤ R := by
    apply (Nat.mul_le_mul_right S (show 8 ≤ S by omega)).trans
    rw [← _root_.sq]
    exact (Nat.pow_le_pow_right sp (by decide : 2 ≤ 1000)).trans hr
  exact_mod_cast hl

theorem far_error (h : Cell R P W c) {k D : ℕ} (hk : k ≤ R) (hd : P^2 ≤ D) :
    k*(16*total P R*reach R*R/(D:ℝ)) ≤ 1/(R:ℝ) := by
  have rp := h.rp
  have pp := h.pp
  have dp := lt_of_lt_of_le (by positivity : 0 < P^2) hd
  apply le_trans (mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr hk)
    (div_le_div_of_nonneg_left (by unfold total reach; positivity) (by positivity : (0:ℝ)<P^2)
      (by exact_mod_cast hd)) (by unfold total reach; positivity) (by positivity))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hl : 16 * (R:ℝ)^171 ≤ P := by
    apply le_trans _ (h.small (by decide : 172 ≤ 20000))
    rw [show (R:ℝ)^172 = R*(R:ℝ)^171 from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 16 ≤ R by linarith [h.large]))
      (by positivity)
  apply le_trans _ (show (P:ℝ) * (16*R^171) ≤ (P:ℝ)^2 by rw [_root_.sq]; gcongr)
  unfold total reach
  exact le_of_eq (by ring)

end Cell
end Niceness.Audit.Upper
