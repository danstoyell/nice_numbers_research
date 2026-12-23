import UpperSlopeGap

/-! The denominator obstruction for every nonexempt test of Section 6. -/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
noncomputable section
set_option maxRecDepth 4000

/-- Use X = R^(1/1000), T = R^20 and N = PT. The exclusive top of the
designated block is Q. The mild extra factor b in Q is covered by X. -/
structure Window (X : ℝ) (P Q T : ℕ) : Prop where
  large : 1000 ≤ X
  length : X^500 ≤ T
  pp : 0 < P
  qp : 0 < Q
  upper : (Q:ℝ) ≤ X^2*P^2*T^2
  lower : (P:ℝ)^2*T^2 ≤ X^2*Q

variable {X : ℝ} {P Q D T q : ℕ} {a s : ℤ}

theorem Window.base (w : Window X P Q T) : 100 ≤ X := by linarith [w.large]
theorem Window.xp (w : Window X P Q T) : 0 < X := by linarith [w.large]
theorem Window.tp (w : Window X P Q T) : 0 < (T:ℝ) := by
  linarith only [w.length,bigpower w.base (by decide : 1 ≤ 500)]

theorem scalar (hx : 100 ≤ X) (qu : (q:ℝ) ≤ X^140) (ha : |(a:ℝ)| ≤ X^10) :
    |3*(q:ℝ)*a| ≤ X^151 := by
  have xp : 0 < X := by linarith
  rw [abs_mul,abs_mul,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [mul_le_mul qu ha (abs_nonneg _) (by positivity),
    absorb hx (by norm_num : (3:ℝ) ≤ 100) (by decide : 150 < 151)]

theorem target_bounds (w : Window X P Q T) (qp : 0 < q) (qu : (q:ℝ) ≤ X^140)
    (ap : a ≠ 0) (ha : |(a:ℝ)| ≤ X^10) :
    let u := (3*(q:ℝ)*P^2)*(a/(Q:ℝ))
    1 ≤ |u| * T^2 * X^2 ∧ |u| * T^2 ≤ X^153 := by
  have xp := w.xp
  have Qp := w.qp
  have tp := w.tp
  have r : 1 ≤ |3*(q:ℝ)*a| := by
    simpa using integer_bound (z:=3*q*a) (by exact_mod_cast
      (show (3:ℤ)*q*a ≠ 0 from mul_ne_zero (by positivity) ap))
  dsimp only
  rw [show 3*(q:ℝ)*P^2*(a/(Q:ℝ)) = 3*q*a * (P:ℝ)^2/Q by ring,
    abs_div,abs_mul,Nat.abs_cast,abs_pow,Nat.abs_cast]
  constructor
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [w.upper,mul_le_mul_of_nonneg_right r (show 0 ≤ X^2*P^2*T^2 by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul (scalar w.base qu ha) w.lower (by positivity) (by positivity)]

theorem obstruction (w : Window X P Q T) (dp : 0 < D)
    (pd : P^2 ∣ D ∨ D ∣ P^2) (qd : Q ∣ D ∨ D ∣ Q)
    (ap : a ≠ 0) (ha : |(a:ℝ)| ≤ X^10) (hs : |(s:ℝ)| ≤ X^10)
    (ne : (a:ℝ)/Q+s/D ≠ 0) (q : ℕ) (qp : 0 < q) (qu : (q:ℝ) ≤ X^140) :
    ¬ NearInteger (q*(3*(P:ℝ)^2*((a:ℝ)/Q+s/D))) (1/(X^24*T^2)) := by
  have xp := w.xp
  have tp := w.tp
  have pp := w.pp
  let u := (3*(q:ℝ)*P^2)*(a/(Q:ℝ))
  let m : ℤ := 3*q*s
  let v := (m:ℝ)*((P^2:ℕ):ℝ)/D
  have ve : v = (3*(q:ℝ)*P^2)*(s/(D:ℝ)) := by unfold v m; push_cast; ring
  have mu : |(m:ℝ)| ≤ X^151 := by simpa only [m,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast] using scalar w.base qu hs
  have gap : |u| ≤ (1+X^10)*|u+v| := by
    rw [ve]
    unfold u
    rw [← mul_add,abs_mul,abs_mul (3*(q:ℝ)*P^2),mul_left_comm (1+X^10)]
    exact mul_le_mul_of_nonneg_left (ratio_gap qd w.qp dp ha hs ne) (abs_nonneg _)
  obtain ⟨lo,hi⟩ : 1 ≤ |u| * T^2 * X^2 ∧ |u| * T^2 ≤ X^153 :=
    target_bounds w qp qu ap ha
  rintro ⟨p,h⟩
  rw [show q*(3*(P:ℝ)^2*((a:ℝ)/Q+s/D)) = u+v by rw [ve]; unfold u; ring] at h
  have e : |u+v-p| *T^2*X^24 ≤ 1 := by
    rw [mul_assoc,mul_comm ((T:ℝ)^2)]
    exact (le_div_iff₀ (by positivity)).mp h
  have far : (1+X^10)*|u+v-p| < |u| := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (T:ℝ)^2*X^2 by positivity)
    apply lt_of_lt_of_le _ (by rw [← mul_assoc];exact lo :
      (1:ℝ) ≤ |u| * ((T:ℝ)^2 * X^2))
    have z : (1+X^10)*X^2 < X^24 := by
      linarith only [grow w.base (by decide : 2 ≤ 12),bigpower w.base (by decide : 1 ≤ 12),
        absorb w.base (by norm_num : (3:ℝ) ≤ 100) (by decide : 12 < 24)]
    rcases (abs_nonneg (u+v-p)).eq_or_lt with hz|hz
    · rw [← hz,mul_zero,zero_mul];norm_num
    linarith only [e,mul_lt_mul_of_pos_right z (show 0 < |u+v-p| * T^2 by positivity)]
  have vp : v-p ≠ 0 := by
    intro eq
    rw [add_sub_assoc,eq,add_zero] at far
    exact far.not_ge (le_mul_of_one_le_left (abs_nonneg _) (by linarith [pow_pos xp 10]))
  have tiny : (1+|(m:ℝ)|)*|v-p| < 1 := by
    have vg : |v-p| * T^2 ≤ X^154 := by
      have ve' := abs_sub (u+v-p) u
      rw [show u+v-p-u = v-p by ring] at ve'
      have small : |u+v-p| ≤ |u| :=
        (le_mul_of_one_le_left (abs_nonneg _) (by linarith [pow_pos xp 10])).trans far.le
      linarith only [hi,mul_le_mul_of_nonneg_right (ve'.trans (add_le_add small le_rfl))
        (sq_nonneg (T:ℝ)),absorb w.base (by norm_num : (2:ℝ)≤100) (by decide : 153<154)]
    have mg : 1+|(m:ℝ)| ≤ X^152 := by
      linarith only [mu,bigpower w.base (by decide : 1≤151),
        absorb w.base (by norm_num : (2:ℝ) ≤ 100) (by decide : 151 < 152)]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (T:ℝ))
    have lt : 2*X^306 ≤ (T:ℝ)^2 :=
      ((absorb w.base (by norm_num : (2:ℝ)≤100) (by decide : 306<500)).trans w.length).trans
        (le_self_pow₀ (by linarith only [w.length,bigpower w.base (by decide : 1≤500)]) (by decide))
    linarith only [mul_le_mul mg vg (by positivity) (by positivity),lt,
      bigpower w.base (by decide : 1≤306)]
  have pe := no_wrap pd (by positivity) dp vp tiny
  rw [pe,sub_zero] at far
  exact far.not_ge gap

end
end Niceness.Audit.UpperSlope
