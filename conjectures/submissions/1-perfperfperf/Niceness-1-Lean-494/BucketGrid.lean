import BucketLift

/-! Sum over short aligned intervals. The top factor is fixed on each interval. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {P K D H S T m B W : ℕ}

def grid (P K H B T : ℕ) (F U G : ℕ → ℂ) (Z : ℕ → ℕ → ℂ) (a : ℕ) :=
  ∑ j ∈ range B, ∑ q ∈ range T, Z j q * block P K H F U G (a+H*j) q

theorem grid_bound (hp : 0 < P) (hk : 0 < K) (hd : 0 < D)
    (hm : m*S ≤ H) (hv : K ∣ m) (hw : W = H*B)
    (F U G : ℕ → ℂ) (hf : ∀ j, ‖F j‖ ≤ 1) (hu : ∀ i, ‖U i‖ ≤ 1)
    (Z : ℕ → ℕ → ℂ) (hz : ∀ i j, ‖Z i j‖ ≤ 1) (a T : ℕ) :
    (S:ℝ)^2 * ‖grid P K H B T F U G Z a‖^2 ≤
      4*(W:ℝ)*T * ∑ d ∈ range S, ((S-d:ℕ):ℝ)*
        (((K*D:ℕ):ℝ)*∑ i ∈ range W, score P K D T G (m*d) (a+i)) := by
  let b := fun j q => block P K H F U G (a+H*j) q
  have e := remove_weight (range B ×ˢ range T) (fun x => Z x.1 x.2)
    (fun x => b x.1 x.2) (fun x _ => hz _ _)
  rw [sum_product,sum_product,card_product,card_range,card_range] at e
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg (S:ℝ))).trans
  rw [mul_left_comm,mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := range B) (fun j _ => lifts hp hk hd hm hv F U G hf hu (a+H*j) T))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_sum, ← mul_sum, sum_comm (s := range B)]
  simp_rw [← mul_sum,hw,real_blocks]
  have r (x y : ℝ) : x*(((K*D:ℕ):ℝ)*y) = ((K*D:ℕ):ℝ)*(x*y) := mul_left_comm _ _ _
  simp_rw [r,← mul_sum]
  simp only [Nat.cast_mul,add_assoc]
  ring

end Niceness.Audit.Bucket
