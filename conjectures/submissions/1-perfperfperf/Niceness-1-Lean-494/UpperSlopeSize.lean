import UpperSlopeReady

/-!
# Explicit parameter choices

Take an integer S between the window size and R^(1/1000), e.g. a
power of b. The choice H=S^400 is valid. The weight tolerance τ may
be as small as 1/S.
-/
namespace Niceness.Audit.UpperSlope
open Finset
noncomputable section

variable {τ : ℝ} {R P Q K W S H : ℕ}

theorem width_ok (sp : 0 < S) (tp : 1/(S:ℝ) ≤ τ) (ws : W ≤ S) :
    (W:ℝ) ≤ 8*S^3*τ := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr ws).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left tp (show 0 ≤ 8*(S:ℝ)^3 by positivity))
  field_simp
  nlinarith [show 1 ≤ (S:ℝ) by exact_mod_cast sp]

set_option exponentiation.threshold 2048 in
theorem Window.sized (w : Window S P Q (R^20)) (sr : S^1000 ≤ R)
    (sh : S^400 ≤ H) (ks : K ≤ S) (tp : 1/(S:ℝ) ≤ τ) : Size S τ R Q K S H := by
  have sl : 1000 ≤ S := by exact_mod_cast w.large
  have sp : 0<S := by omega
  have qp := w.qp
  have su : S^10 ≤ Q := by
    have st : S^500 ≤ R^20 := by exact_mod_cast w.length
    have pp := w.pp
    have l : P^2*(R^20)^2 ≤ S^2*Q := by exact_mod_cast w.lower
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<S^2)
    rw [← pow_add]
    apply le_trans _ l
    exact ((Nat.pow_le_pow_right sp (by decide : 2+10 ≤ 500)).trans st).trans
      ((Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  refine ⟨by omega,le_rfl,su,?_,?_,?_,width_ok sp tp ks,?_⟩
  · exact (Nat.pow_le_pow_left ks 4).trans ((Nat.pow_le_pow_right sp (by decide : 4≤1000)).trans sr)
  · have e := (Nat.mul_le_mul_right (S^320) (show 3 ≤ S by omega)).trans (show S*S^320 ≤ H by
      rw [← pow_succ']; exact (Nat.pow_le_pow_right sp (by decide : 320+1 ≤ 400)).trans sh)
    rw [mul_assoc,← pow_add]
    exact_mod_cast e
  · have e := (Nat.mul_le_mul_right (S^324) (show 3 ≤ S by omega)).trans (show S*S^324 ≤ R by
      rw [← pow_succ']; exact (Nat.pow_le_pow_right sp (by decide : 324+1 ≤ 1000)).trans sr)
    rw [mul_assoc,← pow_add]
    exact_mod_cast e
  apply le_trans _ tp
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr ks) 2) (show 0 ≤ 264/(S:ℝ)^4 by positivity))
  field_simp
  linarith [w.large]

end
end Niceness.Audit.UpperSlope
