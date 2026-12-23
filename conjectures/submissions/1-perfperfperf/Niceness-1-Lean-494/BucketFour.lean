import BucketLift

/-! The second moment along the lifts gives four copies. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

def strand (P T : ℕ) (G : ℕ → ℂ) (v x : ℕ) :=
  ∑ q ∈ range T, pair G v (x+P*q)

def four (P R : ℕ) (G : ℕ → ℂ) (v x j i : ℕ) : ℂ :=
  ∑ z ∈ range R, pair G v (x+z+P*i) * conj (pair G v (x+z+P*j))

def phased (ξ : ℝ) (G : ℕ → ℂ) (n : ℕ) := turnZ (ξ*n) * G n

variable {P T R W : ℕ} {G : ℕ → ℂ}

theorem strand_cap (hg : ∀ n, ‖G n‖ ≤ 1) (v x : ℕ) :
    ‖strand P T G v x‖ ≤ T := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range T) (fun i _ => pair_bound hg v (x+P*i))

theorem strand_phase (G : ℕ → ℂ) (ξ : ℝ) (v x : ℕ) :
    ‖strand P T (phased ξ G) v x‖ = ‖strand P T G v x‖ := by
  have e (n : ℕ) : pair (phased ξ G) v n = conj (turnZ (ξ*v))*pair G v n := by
    rw [pair,phased,phased,Nat.cast_add,mul_add,turn_add,map_mul,map_mul,pair]
    have u : turnZ (ξ*n) * conj (turnZ (ξ*n)) = 1 := by
      simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,turn_norm]
    linear_combination (G n * conj (turnZ (ξ*v)) * conj (G (n+v))) * u
  simp only [strand,e,← mul_sum,norm_mul,RCLike.norm_conj,turn_norm,one_mul]

theorem four_bound (G : ℕ → ℂ) (v x : ℕ) :
    ∑ z ∈ range R, ‖strand P T G v (x+z)‖^2 ≤
      ∑ j ∈ range T, ∑ i ∈ range T, ‖four P R G v x j i‖ := by
  have e : (∑ z ∈ range R, ‖strand P T G v (x+z)‖^2) =
      (∑ j ∈ range T, ∑ i ∈ range T, four P R G v x j i).re := by
    unfold four
    rw [sum_comm (s := range T) (t := range T)]
    simp_rw [← sum_comm (s := range R)]
    simp only [← sum_mul, ← map_sum, ← mul_sum, Complex.re_sum, Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq,strand]
  rw [e, Complex.re_sum]
  exact sum_le_sum fun j _ => by rw [Complex.re_sum]; exact sum_le_sum fun i _ => Complex.re_le_norm _

end Niceness.Audit.Bucket
