import ManyStripParticle

/-! # The size conditions on one interior strip -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle

variable {b t n m P T N R j K : ℕ} {A B : ℝ}

theorem strip_order (hb : 1000 ≤ b) (ht : t ≤ b) :
    ((b^t)^20)^4 * b ≤ 2^(b^3) := by
  rw [←pow_mul,←pow_mul,←pow_succ]
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le _)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he : t*(20*4)+1 ≤ b^2 := by
    nlinarith
  rw [show b^3 = b*b^2 by ring]
  exact Nat.mul_le_mul_left _ he

theorem strip_frequency (hb : 1000 ≤ b) (ht : 0<t)
    (hu : (b^t)^20 ≤ R) (hc : m ≤ t/10) :
    m*(((b^t)^20)^4*b) ≤ R^5 := by
  have hm : m ≤ b^t := le_trans (by omega : m ≤ t)
    ((Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_left (by omega) _))
  apply le_trans _ (Nat.pow_le_pow_left hu 5)
  apply le_trans (Nat.mul_le_mul_right _ hm)
  rw [←pow_mul,←pow_mul,←pow_succ,←pow_add,←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem strip_room (hr : 1000 ≤ R) (hp : R^100 ≤ P)
    (ht : P*R^100 ≤ T) (ha0 : 0 ≤ A) (hb0 : 0 ≤ B) (ha : A ≤ R) (hb : B ≤ (R:ℝ)^5)
    {C : ℝ} (hc : 0 ≤ C) (hu : C ≤ R) :
    6*C*P*(A/T+B/(P:ℝ)^2) < 1 := by
  have rl : (1000:ℝ) ≤ R := by exact_mod_cast hr
  have rp : 0 < R := by omega
  have pp := (pow_pos rp 100).trans_le hp
  have tp := (Nat.mul_pos pp (pow_pos rp 100)).trans_le ht
  have h6 : (24:ℝ) ≤ R := by linarith
  have h₁ : 6*C*P*(A/T) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6*(R:ℝ)*P*R := by gcongr
      _ ≤ 1/4*(P*(R:ℝ)^3) := by nlinarith [mul_le_mul_of_nonneg_right h6 (show (0:ℝ) ≤ P*(R:ℝ)^2 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right rp (by decide : 3 ≤ 100))).trans ht)
        (by norm_num)
  have h₂ : 6*C*P*(B/(P:ℝ)^2) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6*(R:ℝ)*P*(R:ℝ)^5 := by gcongr
      _ ≤ 1/4*((R:ℝ)^7*P) := by nlinarith [mul_le_mul_of_nonneg_right h6 (show (0:ℝ) ≤ P*(R:ℝ)^6 by positivity)]
      _ ≤ _ := by
        rw [_root_.sq (P:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.pow_le_pow_right rp (by decide : 7 ≤ 100)).trans hp)
          (by positivity)) (by norm_num)
  rw [mul_add]
  linarith

theorem strip_width (hr : 1000 ≤ R) (ht : 0 < T)
    (hw : T*R^100 ≤ P*N^(j-1)) {C : ℝ} (hu : C ≤ R) :
    2*(C/R)*T < P*(N:ℝ)^(j-1) := by
  have rp : 0 < R := by omega
  calc
    _ ≤ 2*((R:ℝ)/R)*T := by gcongr
    _ = T*2 := by rw [div_self (by positivity),mul_one,mul_comm]
    _ < _ := by
      have h : 2 < R^100 := lt_of_lt_of_le (by omega : 2 < R)
        (Nat.le_self_pow (by decide) _)
      exact_mod_cast lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h ht) hw

theorem strip_low (hr : 1000 ≤ R) (hp : 0 < P) (ht : 0 < T)
    (hw : T*R^100 ≤ P^2) (hb : B ≤ (R:ℝ)^5) :
    B/(P:ℝ)^2 ≤ 1/(2*T) := by
  have rp : 0 < R := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h : R^5*(2*T) ≤ P^2 := by
    rw [←mul_assoc, mul_comm _ T]
    apply le_trans (Nat.mul_le_mul_left T _) hw
    apply le_trans (Nat.mul_le_mul_left _ (by omega : 2 ≤ R))
    rw [←pow_succ]
    exact Nat.pow_le_pow_right rp (by decide)
  exact_mod_cast h

end Niceness.Audit.Many
