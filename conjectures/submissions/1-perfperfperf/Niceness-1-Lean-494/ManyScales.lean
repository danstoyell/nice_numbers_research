import ManySmooth
import PairedLayoutScale

/-! # Integer scale comparisons for sparse paired frequencies -/
noncomputable section
namespace Niceness.Audit.Many
open Finset PairedLayout

variable {b n L u j a t : ℕ}

def chargeBase (b t : ℕ) : ℝ := ((b^t:ℕ):ℝ)^32

theorem charge_size (hb : 1000 ≤ b) (hw : 32*t*charge n ≤ u) :
    chargeBase b t ^ charge n ≤ ((b^u:ℕ):ℝ) := by
  rw [chargeBase,Nat.cast_pow,←pow_mul,←pow_mul,Nat.mul_left_comm t 32,←Nat.mul_assoc 32 t]
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0<b) hw

theorem charge_large (hb : 1000 ≤ b) (ht : 0 < t) : 100 ≤ chargeBase b t := by
  have hw : (100:ℝ) ≤ ((b^t:ℕ):ℝ) := by
    exact_mod_cast (show 100 ≤ b^t from (by omega : 100 ≤ b).trans (Nat.le_self_pow ht.ne' b))
  exact hw.trans (le_self_pow₀ (by linarith) (by decide : (32:ℕ) ≠ 0))

theorem charge_dense (hb : 1000 ≤ b) (ht : 0 < t) {τ : ℝ}
    (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ) : 1 ≤ chargeBase b t * (τ/64)^2 := by
  let V := ((b^t:ℕ):ℝ)
  have hw : (100:ℝ) ≤ V := by
    unfold V
    exact_mod_cast (show 100 ≤ b^t from (by omega : 100 ≤ b).trans (Nat.le_self_pow ht.ne' b))
  have vp : 0 < V := by linarith
  change 1 ≤ V^32 * (τ/64)^2
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hτ (by norm_num : (0:ℝ) ≤ 64)) 2) (by positivity : 0 ≤ V^32))
  change 1 ≤ V^32 * (1/V/64)^2
  field_simp
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ V) (by decide : 2 ≤ 30))
  nlinarith

theorem charge_small (p : Pick L u j a t) (hb : 1000 ≤ b) (hw : 32*t*charge n ≤ u) :
    12 * chargeBase b t ^ charge n * ((b^t:ℕ):ℝ)^4 < PairedLayout.Q b L u a t := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (charge_size hb hw) (by norm_num : (0:ℝ) ≤ 12)) (by positivity))
  have h : 12*b^u*(b^t)^4 < PairedLayout.Q b L u a t := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 12 ≤ b)))
    rw [←pow_succ',←pow_mul,←pow_add,PairedLayout.Q]
    apply Nat.pow_lt_pow_right (by omega)
    have := p.tu
    have := p.up
    have := p.lowerQ
    unfold q
    omega
  exact_mod_cast h

theorem charge_scale (p : Pick L u j a t) (hb : 1000 ≤ b) (hw : 32*t*charge n ≤ u) :
    2 * chargeBase b t ^ charge n * PairedLayout.Q b L u a t < (R b u:ℝ) * P b L u := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (charge_size hb hw) (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  have h : 2*b^u*PairedLayout.Q b L u a t < R b u * P b L u := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ b)))
    rw [←pow_succ',PairedLayout.Q,R,P,←pow_add,←pow_add]
    apply Nat.pow_lt_pow_right (by omega)
    have := p.up
    have := p.upperQ
    unfold q step
    omega
  exact_mod_cast h

end Niceness.Audit.Many
