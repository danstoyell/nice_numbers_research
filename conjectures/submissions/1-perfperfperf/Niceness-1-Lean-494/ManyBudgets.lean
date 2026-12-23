import PairedLayoutScale

/-! # Fourier mass budget and room for the paired sparse frequencies -/
noncomputable section
namespace Niceness.Audit.Many
open PairedLayout

variable {b n L u j a t : ℕ}

def smoothOrder (b u : ℕ) := (b^(4500*u))^4

theorem order_size (p : Scale L u) (hb : 1000 ≤ b) (hl : L ≤ b) :
    smoothOrder b u * b ≤ 2^(b^3) := by
  have := p.lower
  have := p.up
  rw [smoothOrder,←pow_mul,←pow_succ]
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le _)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.mul_le_mul_left _ (by omega : 4500*u*4+1 ≤ b))
  rw [←sq]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem budget_size (p : Pick L u j a t) (hb : 1000 ≤ b) (hc : n ≤ t/10) :
    n*(smoothOrder b u*b) ≤ (R b u)^4 := by
  have h := p.tu
  have hu := p.up
  have hn : n ≤ b^u :=
    le_trans (by omega : n ≤ u) ((Nat.lt_two_pow_self (n := u)).le.trans
      (Nat.pow_le_pow_left (by omega) _))
  apply le_trans (Nat.mul_le_mul_right _ hn)
  rw [smoothOrder,R,←pow_mul,←pow_succ,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by unfold step; omega)

theorem budget_square (p : Pick L u j a t) (hb : 1000 ≤ b) (hj : j = 2) :
    6 * (R b u)^4 * (2*P₀ b L u*(R b u)^5)*PairedLayout.Q b L u a t ≤ P b L u := by
  have hq : PairedLayout.Q b L u a t ≤ (R b u)^2 := by
    rw [PairedLayout.Q,R,←pow_mul]
    have := p.short hj
    apply Nat.pow_le_pow_right (by omega)
    unfold q step
    omega
  have hr : 12 ≤ R b u := by
    have := p.up
    exact (by omega : 12 ≤ b).trans (Nat.le_self_pow (by unfold step; omega) _)
  apply le_trans (Nat.mul_le_mul_left _ hq)
  rw [show 6*(R b u)^4*(2*P₀ b L u*(R b u)^5)*(R b u)^2 =
    12*(R b u)^11*P₀ b L u by ring,p.period]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.mul_le_mul_right _ hr)
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem budget_cube (p : Pick L u j a t) (hb : 1000 ≤ b) :
    2*(R b u)^4*PairedLayout.Q b L u a t ≤ P b L u := by
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ b)))
  rw [R,←pow_mul,←pow_succ',PairedLayout.Q,P,←pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have := p.up
  have hu := p.upperQ
  unfold step at hu
  have := p.lowerQ
  unfold q step
  omega

end Niceness.Audit.Many
