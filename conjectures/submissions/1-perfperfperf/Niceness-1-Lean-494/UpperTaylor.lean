import UpperRoom

/-! # Linearization errors for all nuisance windows -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 4000

variable {R P W c D Q K S : ℕ} {x v z : ℤ} {i j : ℕ} {τ : ℝ}

theorem quadratic_error (h : Cell R P W c) (hd : P ≤ D) {z : ℝ} (hz : |z| ≤ R)
    (a : ℝ) :
    |2*a/D*z + a^2/D - (a+z)^2/D| ≤ 8/(R:ℝ) := by
  have rp := h.rp
  have dp := h.pp.trans_le hd
  rw [show 2*a/D*z + a^2/D - (a+z)^2/D = -(z^2/D) by ring, abs_neg,
    abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have hr : z^2 ≤ (R:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hl : (R:ℝ)^2 * R ≤ D :=
    by rw [← pow_succ];exact (h.small (by decide)).trans (Nat.cast_le.mpr hd)
  exact (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg R)).trans
    (hl.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

theorem cubic_error (h : Cell R P W c) (hd : P*R^23 ≤ D) {z : ℝ} (hz : |z| ≤ R)
    {a : ℝ} (ha : |a| ≤ 2*total P R) :
    |3*a^2/D*z + a^3/D - (a+z)^3/D| ≤ 8/(R:ℝ) := by
  have rp := h.rp
  have pp := h.pp
  have dp := lt_of_lt_of_le (by positivity : 0 < P*R^23) hd
  rw [show 3*a^2/D*z + a^3/D - (a+z)^3/D = -((3*a+z)*z^2/D) by ring, abs_neg,
    abs_div,Nat.abs_cast, abs_mul,abs_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : |3*a+z| ≤ 8*total P R := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith [h.short.trans h.reach_le]
  have hu := mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by positivity) (by unfold total; positivity)
  apply (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg R)).trans
  have hd' : (P:ℝ)*R^23 ≤ D := by exact_mod_cast hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ)≤8))
  unfold total
  exact le_of_eq (by ring)

namespace Band
variable {b : Band}

theorem hop_le (b : Band) (v : ℤ) : |(b.hop v:ℝ)| ≤ |(v:ℝ)| := by
  unfold hop
  split <;> simp

theorem slope_eq (hd : 0 < b.width) :
    (b.win P x v i j).slope =
      if b.a = 2 then 2*(b.base P x v i j:ℝ)/b.D
      else 3*((b.anchor P x i j + b.drift P v:ℤ):ℝ)^2/b.D := by
  simp only [win,beta,top,Nat.cast_mul]
  split <;> rw [← div_div,mul_div_cancel₀ _ (by positivity)]

theorem close (h : Cell R P W c) (hb : b.Valid R P Q K S) (hs : S ≤ R)
    (hx : |(b.anchor P x i j:ℝ)| ≤ total P R) (hv : |(v:ℝ)| ≤ reach R)
    (hz : |(z:ℝ)| ≤ R) (ht : 8/(R:ℝ) ≤ τ) :
    |(b.win P x v i j).slope*z + (b.win P x v i j).offset - b.actual P x v i j z| ≤ τ := by
  rw [slope_eq hb.wp,actual]
  simp only [win]
  rcases hb.kind with ⟨ha,hl⟩|⟨ha,_,hd,_⟩
  · rw [ha,ite_eq_left rfl]
    exact (quadratic_error h hl.1 hz _).trans ht
  rw [ha,ite_eq_right (by decide : (3:ℕ) ≠ 2)]
  have hh := (b.hop_le v).trans hv
  by_cases ht' : P^2 < b.top
  · rw [drift,ite_eq_left ht',add_zero,base,Int.cast_add,← abs_neg,neg_sub]
    have he := taylor (Nat.cast_nonneg R) h.short h.reach_le hx hh hz
    rw [div_mul_eq_mul_div,← add_div,←sub_div,abs_div,Nat.abs_cast]
    rw [add_comm (3*(b.anchor P x i j:ℝ)^2*z)]
    apply (div_le_div_of_nonneg_right he (Nat.cast_nonneg b.D)).trans
    have ht'' := h.far_error (hb.wu.trans hs) ht'.le
    rw [top,Nat.cast_mul,← div_div,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.wp.ne')] at ht''
    exact ht''.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8)
      (Nat.cast_nonneg R)).trans ht)
  · rw [drift,ite_eq_right ht']
    have hu : |(b.base P x v i j:ℝ)| ≤ 2*total P R := by
      rw [base,Int.cast_add]
      exact (abs_add_le _ _).trans ((add_le_add hx (hh.trans h.reach_le)).trans_eq
        (two_mul _).symm)
    exact (cubic_error h hd hz hu).trans ht

end Band
end Niceness.Audit.Upper
