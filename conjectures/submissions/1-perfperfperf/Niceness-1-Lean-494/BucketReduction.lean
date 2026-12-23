import BucketSquare

noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper UpperSlope AuxNiceness.C3 AuxNiceness.C3.Cost.Mid
open scoped Classical
variable {R P W T b : ℕ} {F U G Z : ℕ → ℂ} {y : ℝ}

theorem jumps_small (rp : 0 < R) (br : b ≤ R) (M : ℕ)
    (j : (jumpsY M Z).card ≤ (M / R^200)*b^2)
    (hy : 1/(R:ℝ) ≤ y^4) (yp : 0 ≤ y) (yu : y ≤ 1) :
    2*((R^185:ℕ):ℝ)*(jumpsY M Z).card ≤ 2*y*M := by
  have q := (hy.trans (pow_le_pow_of_le_one yp yu (show 1 ≤ 4 by decide)))
  rw [pow_one] at q
  have d : R * (R^185 * (jumpsY M Z).card) ≤ M := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ j)).trans
    rw [show R * (R^185 * (M/R^200*b^2)) = (R*R^185*b^2)*(M/R^200) by ring]
    apply le_trans _ (Nat.mul_div_le M (R^200))
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left br 2)).trans
    rw [← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right rp (by decide)
  have e : (R:ℝ) * (((R^185:ℕ):ℝ)*(jumpsY M Z).card) ≤ M := by exact_mod_cast d
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q
    (show (0:ℝ) ≤ 2 by norm_num)) (Nat.cast_nonneg M))
  have rr : (0:ℝ) < R := by positivity
  field_simp
  <;> linarith

theorem reduction (rl : 1000 ≤ R) (br : b ≤ R)
    (room : R^20000 ≤ W) (base : P=W*R^210) (tp : 0 < T)
    (hd : R^185 ∣ W) (hf : ∀ x, ‖F x‖ ≤ 1) (hu : ∀ x, ‖U x‖ ≤ 1)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hz : ∀ x, ‖Z x‖ ≤ 1)
    (j : (jumpsY (P*T) Z).card ≤ (P*T / R^200)*b^2)
    (hy : 1/(R:ℝ) ≤ y^4) (yp : 0 ≤ y) (yu : y ≤ 1)
    (good : ∀ u, Selection R W P u → Plenty R W P T u G y) (ξ : ℝ) :
    ‖∑ n ∈ range (P*T), Z n * product P (R^23) F U (phased ξ G) n‖ ≤
      1002*y*((P*T:ℕ):ℝ) := by
  have rp : 0 < R := by omega
  obtain ⟨u,sel⟩ := select rp W P
  have dm : R^185 ∣ P*T := by rw [base]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  obtain ⟨B,hb⟩ := hd
  have s := square sel rl room base tp hb hf hu hg hz hy yp yu (good u sel) ξ
  have cap (x) : ‖product P (R^23) F U (phased ξ G) x‖ ≤ 1 := by
    rw [product,phased,norm_mul,norm_mul,norm_mul,turn_norm,one_mul]
    exact (mul_le_of_le_one_left (by positivity) (hf _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hg _))
  have e := (freeze (pow_pos rp 185) dm hz cap).trans (jumps_small rp br _ j hy yp yu)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add e s).trans_eq (by push_cast;ring))

end Niceness.Audit.Bucket
#print axioms Niceness.Audit.Bucket.reduction
