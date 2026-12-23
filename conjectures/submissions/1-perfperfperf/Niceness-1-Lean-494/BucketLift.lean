import BucketRow
import BucketClose

/-! Regrouping across the lifts without taking absolute values prematurely. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {P K D J H S T m : ℕ}

theorem pair_bound {f : ℕ → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) (v x : ℕ) :
    ‖pair f v x‖ ≤ 1 := by
  rw [pair,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans (h _)

def score (P K D T : ℕ) (G : ℕ → ℂ) (v x : ℕ) :=
  if hit P K D x v then ‖∑ q ∈ range T, pair G v (x+P*q)‖ else (0:ℝ)

theorem lift_sum {a v i : ℕ} (G U : ℕ → ℂ) (hu : ∀ x, ‖U x‖ ≤ 1) :
    (∑ q ∈ range T, if gate P K D H a v i then
      (pair (fun x => U (x%P)) v (a+i) * pair G v (a+i+P*q)).re else 0)
        ≤ score P K D T G v (a+i) := by
  by_cases he : gate P K D H a v i
  · simp only [he,ite_true,score,he.2,← Complex.re_sum,← mul_sum]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pair_bound (fun _ => hu _) _ _)
  simp only [he,ite_false,sum_const_zero,score]
  split <;> simp

theorem score_cap {G : ℕ → ℂ} (hg : ∀ x, ‖G x‖ ≤ 1) (v x : ℕ) :
    score P K D T G v x ≤ T := by
  unfold score
  split
  · apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := range T) (fun q _ => pair_bound hg v (x+P*q))
  positivity

theorem score_kernel (hp : 0 < P) (hk : 0 < K) (hj : 0 < J) (hd : K*D = 32*J)
    (G : ℕ → ℂ) (v x : ℕ) :
    ((K*D:ℕ):ℝ)*score P K D T G v x ≤
      128*fejAB J ((x:ℝ)^3/(P*K:ℝ)-((x+v:ℕ):ℝ)^3/(P*K:ℝ)) *
        ‖∑ q ∈ range T, pair G v (x+P*q)‖ := by
  unfold score
  split
  · rename_i he
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [hd,Nat.cast_mul,Nat.cast_ofNat]
    linarith [majorant hp hk hj hd he]
  rw [mul_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (fej_posAB _ _)) (norm_nonneg _)

def block (P K H : ℕ) (F U G : ℕ → ℂ) (a q : ℕ) :=
  ∑ i ∈ range H, product P K F U G (a+i+P*q)

theorem lifts (hp : 0 < P) (hk : 0 < K) (hd : 0 < D)
    (hm : m*S ≤ H) (hv : K ∣ m)
    (F U G : ℕ → ℂ) (hf : ∀ j, ‖F j‖ ≤ 1) (hu : ∀ i, ‖U i‖ ≤ 1) (a T : ℕ) :
    (S:ℝ)^2 * ∑ q ∈ range T, ‖block P K H F U G a q‖^2 ≤
      ↑(K*D:ℕ) * (4*(H:ℝ)*∑ d ∈ range S, ((S-d:ℕ):ℝ)*∑ i ∈ range H,
        score P K D T G (m*d) (a+i)) := by
  rw [mul_sum]
  refine (sum_le_sum (fun q _ => row hp hk hd hm hv F U G hf a q)).trans ?_
  rw [← mul_sum, ← mul_sum, sum_comm (s := range T)]
  gcongr with d hd
  rw [← mul_sum, sum_comm (s := range T)]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => lift_sum G U hu)) (Nat.cast_nonneg _)

end Niceness.Audit.Bucket
