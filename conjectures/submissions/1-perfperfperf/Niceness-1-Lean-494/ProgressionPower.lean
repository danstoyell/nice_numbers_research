import ProgressionEdge

/-! # Weyl savings at the bottom scale of each paired window -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R P D j d : ℕ}

structure Place (R P D j : ℕ) : Prop where
  large : 32 ≤ R
  width : R^200 ≤ P
  dp : 0 < D
  low : P ≤ D*R^100
  high : (j=2 ∧ D ≤ P*R^2) ∨ (j=3 ∧ D ≤ P^2)

namespace Place

theorem rp (h : Place R P D j) : 0 < R := by linarith [h.large]
theorem pp (h : Place R P D j) : 0 < P := lt_of_lt_of_le (pow_pos h.rp _) h.width

theorem size (h : Place R P D j) : (R^4)^16 ≤ P*R^2 := by
  rw [← pow_mul]
  exact ((Nat.pow_le_pow_right h.rp (by decide : 4*16 ≤ 200)).trans h.width).trans
    (Nat.le_mul_of_pos_right _ (pow_pos h.rp _))

theorem bound (h : Place R P D j) (du : d ≤ R) :
    24*(d/(D:ℝ))*((R^4:ℕ):ℝ)^14 ≤ 1 := by
  have rp := h.rp
  have dp := h.dp
  have b : 24*d*(R^4)^14 ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos rp 100)
    apply le_trans _ (h.width.trans h.low)
    apply (Nat.mul_le_mul_right (R^100) (Nat.mul_le_mul_right ((R^4)^14)
      (Nat.mul_le_mul (show 24≤R by linarith [h.large]) du))).trans
    rw [← _root_.sq,← pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right rp (by decide)
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast b

theorem budget (h : Place R P D j) :
    11*((P*R^2:ℕ):ℝ)/((R^4:ℕ):ℝ) ≤ ((P*R:ℕ):ℝ)/R := by
  have rp := h.rp
  have pp := h.pp
  push_cast
  field_simp
  nlinarith [show (11:ℝ) < R by exact_mod_cast (show 11 < R by linarith [h.large])]

theorem shifted (h : Place R P D j) (dp : 0 < d) (du : d ≤ R) (a : ℝ) :
    ‖∑ i ∈ range (P*R), turnZ (d * (((i:ℝ)+a)^j/D))‖ ≤ ((P*R:ℕ):ℝ)/R := by
  have rp := h.rp
  have mp := h.dp
  have hl : 12 ≤ R^4 :=
    (show 12≤R by linarith [h.large]).trans (Nat.le_self_pow (by decide) _)
  have hr : P*R ≤ P*R^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have lo (n : ℕ) (hD : D ≤ (P*R^2)^n) :
      1 ≤ d/(D:ℝ)*((P*R^2:ℕ):ℝ)^n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hD.trans (Nat.le_mul_of_pos_left _ dp)
  apply le_trans _ h.budget
  rcases h.high with ⟨rfl,hd⟩|⟨rfl,hd⟩
  · have l := lo 1 (by simpa using hd)
    rw [pow_one] at l
    have h1 := low_quadratic hl h.size hr
      (show 1 ≤ 2*(d/(D:ℝ))*((P*R^2:ℕ):ℝ) by linarith)
      (le_trans (by gcongr <;> norm_num; exact one_le_pow₀ (by exact_mod_cast rp))
        (h.bound du)) (2*a*d/D) (a^2*d/D)
    apply le_trans _ (h1.trans (by gcongr;norm_num))
    apply le_of_eq
    apply congrArg norm
    apply sum_congr rfl
    intro i _
    apply congrArg turnZ
    ring
  · have h1 := cubicAC hl h.size hr
      (lo 2 (hd.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (pow_pos rp _)) _)))
      (h.bound du) (3*a*d/D) (3*a^2*d/D) (a^3*d/D)
    apply le_trans _ h1
    apply le_of_eq
    apply congrArg norm
    apply sum_congr rfl
    intro i _
    apply congrArg turnZ
    ring

end Place
end Niceness.Audit.Progression
