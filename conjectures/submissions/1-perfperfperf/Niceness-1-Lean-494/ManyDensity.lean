import ManyHits

/-! # Conditional extraction from positive averages -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl
open scoped Classical BigOperators

variable {X : Type} {S : Finset X} {K : ℝ}

theorem high_points {f : X → ℝ} (hk : 100 ≤ K) (hf : ∀ i ∈ S, f i ≤ 1)
    (h : 1 ≤ K * 𝔼 i ∈ S, f i) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ K^2 * T.card ∧ ∀ i ∈ T, 1 ≤ K^2 * f i := by
  let P := fun i => 1 ≤ K^2 * f i
  let T := S.filter P
  refine ⟨T,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have kp : 0 < K := by linarith
  by_cases hs : S.card = 0
  · rw [hs,Nat.cast_zero]; positivity
  have hs' : 0 < (S.card:ℝ) := by positivity
  rw [expect_eq_sum_div_card,←mul_div_assoc,one_le_div hs'] at h
  have hd : K^2 * ∑ i ∈ S, f i ≤ S.card + K^2*T.card := by
    rw [mul_sum]
    apply le_trans (b := ∑ i ∈ S, ((1:ℝ) + if P i then K^2 else 0))
    · apply sum_le_sum
      intro i hi
      split
      · have := mul_le_mul_of_nonneg_left (hf i hi) (sq_nonneg K)
        linarith
      · rename_i hi'
        simp only [P,not_le] at hi'
        linarith
    · rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        mul_one,mul_comm _ (K^2)]
  linarith only [hd,mul_le_mul_of_nonneg_left h kp.le,
    mul_le_mul_of_nonneg_right (show 2 ≤ K by linarith) hs'.le]

end Niceness.Audit.Many
