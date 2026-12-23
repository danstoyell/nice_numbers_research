import BucketColumn
import BucketGrid

/-! Sum the first-square estimates, including the diagonal. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper UpperSlope
open scoped Classical ComplexConjugate

variable {R P W T : ℕ} {u : ℕ → ℕ} {G : ℕ → ℂ} {y : ℝ}

def bins (R : ℕ) := 32*R

theorem count (R : ℕ) : R^23*bins R = 32*modes R := by
  unfold modes bins
  ring

def toll (R W P T : ℕ) (u : ℕ → ℕ) (ξ : ℝ) (G : ℕ → ℂ) (a d : ℕ) :=
  ((R^23*bins R:ℕ):ℝ) * ∑ i ∈ range W,
    score P (R^23) (bins R) T (phased ξ G) (R^23*u a*d) (W*a+i)

theorem zero (hg : ∀ x, ‖G x‖ ≤ 1) (u : ℕ → ℕ) (ξ : ℝ) (a d : ℕ) :
    toll R W P T u ξ G a d ≤ ((32*modes R:ℕ):ℝ)*W*T := by
  have h (n) : ‖phased ξ G n‖ ≤ 1 := by
    rw [phased,norm_mul,AuxNiceness.C3.turn_norm,one_mul]
    apply hg
  rw [toll,count,mul_assoc _ (W:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum (fun i _ => score_cap h (R^23*u a*d) (W*a+i))).trans
  simp

theorem charge (rp : 0 < R) (pp : 0 < P)
    (u : ℕ → ℕ) (ξ : ℝ) (G : ℕ → ℂ) (a d : ℕ) :
    toll R W P T u ξ G a d ≤ 128*column R P T W (u a*d) (W*a) G := by
  rw [toll,column,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  apply (score_kernel pp (pow_pos rp _) (pow_pos rp _) (count R) _ _ _).trans_eq
  rw [mul_assoc,← strand_phase G ξ]
  unfold weight modes phaseDiff phaseBase strand
  rw [Nat.mul_assoc,Nat.cast_pow]

theorem off_diagonal (sel : Selection R W P u) (rl : 1000 ≤ R)
    (room : R^20000 ≤ W) (base : P=W*R^210) (tp : 0 < T)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hy : 1/(R:ℝ) ≤ y^4)
    (good : Plenty R W P T u G y) (ξ : ℝ) :
    (∑ d ∈ (range (R^25)).erase 0, ∑ a ∈ range (R^210),
       ((R^25-d:ℕ):ℝ) * toll R W P T u ξ G a d)
        ≤ ((R^25:ℕ):ℝ)^2*P*T*(128*(3*y^2 + 1028/R)) := by
  have rp : 0 < R := by omega
  have wp := (pow_pos rp 20000).trans_le room
  have pp : 0 < P := by rw [base];positivity
  have b := pooled sel rl room base tp hg hy good
  apply le_trans _ ((mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ ((R^25:ℕ):ℝ)*128 by positivity)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  refine (mul_le_mul_of_nonneg_left (charge rp pp u ξ G a d) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (R^25) d)
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    mul_nonneg (weight_pos _ _ _ _ _) (norm_nonneg _))

end Niceness.Audit.Bucket
