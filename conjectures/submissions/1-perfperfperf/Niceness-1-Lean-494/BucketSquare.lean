import BucketTotal
import BucketFreeze

noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper UpperSlope AuxNiceness.C3.Cost
open scoped Classical
variable {R P W T B : ℕ} {u : ℕ → ℕ} {F U G Z : ℕ → ℂ} {y : ℝ}

theorem small_rate (R : ℕ) (hy : 1/(R:ℝ) ≤ y^4) (yp : 0 ≤ y) (yu : y ≤ 1) :
    4 * (32/(R:ℝ) + 128*(3*y^2 + 1028/R)) ≤ (1000*y)^2 := by
  have q := hy.trans (pow_le_pow_of_le_one yp yu (show 2 ≤ 4 by decide))
  simp only [div_eq_mul_inv] at q ⊢
  linarith [sq_nonneg y]

theorem square (sel : Selection R W P u) (rl : 1000 ≤ R)
    (room : R^20000 ≤ W) (base : P=W*R^210) (tp : 0 < T)
    (hb : W=R^185*B) (hf : ∀ x, ‖F x‖ ≤ 1) (hu : ∀ x, ‖U x‖ ≤ 1)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hz : ∀ x, ‖Z x‖ ≤ 1)
    (hy : 1/(R:ℝ) ≤ y^4) (yp : 0 ≤ y) (yu : y ≤ 1)
    (good : Plenty R W P T u G y) (ξ : ℝ) :
    ‖∑ n ∈ range (P*T), Z (R^185*(n/R^185)) *
      product P (R^23) F U (phased ξ G) n‖ ≤ 1000*y*P*T := by
  have rp : 0 < R := by omega
  have wp := (pow_pos rp 20000).trans_le room
  have pp : 0 < P := by rw [base]; positivity
  let V := fun a => grid P (R^23) (R^185) B T F U (phased ξ G) (atBase P W (R^185) Z a) (W*a)
  have step (a : ℕ) : R^23*u a*R^25 ≤ R^185 := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sel.cap a))).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right rp (by decide)
  have d (a : ℕ) : ((R^25:ℕ):ℝ)^2*‖V a‖^2 ≤ 4*(W:ℝ)*T*
      ∑ j ∈ range (R^25), ((R^25-j:ℕ):ℝ)*toll R W P T u ξ G a j :=
    grid_bound pp (pow_pos rp _) (show 0 < bins R by unfold bins; positivity)
      (step a) (dvd_mul_right _ _) hb F U _ hf hu _ (fun _ _ => hz _) (W*a) T
  have c := remove_weight (range (R^210)) (fun _ => 1) V (by simp)
  simp only [one_mul,card_range] at c
  have e := sum_le_sum (s:=range (R^210)) fun a _ => d a
  rw [← mul_sum,← mul_sum] at e
  rw [assembleGrid (pow_pos rp 185) hb base]
  change ‖∑ a ∈ range (R^210), V a‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ((R^25:ℕ):ℝ)^2 by positivity)
  apply (mul_le_mul_of_nonneg_left c (by positivity)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (triangle sel rl room base tp hg hy good ξ) (by positivity)) (by positivity)).trans
  have t := mul_le_mul_of_nonneg_left (small_rate R hy yp yu)
    (show 0 ≤ ((R^25:ℕ):ℝ)^2*(P:ℝ)^2*(T:ℝ)^2 by positivity)
  rw [base,Nat.cast_mul] at t ⊢
  linarith only [t]

end Niceness.Audit.Bucket
