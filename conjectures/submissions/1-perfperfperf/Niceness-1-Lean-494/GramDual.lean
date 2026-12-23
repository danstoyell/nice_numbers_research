import FrequencySum
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
open scoped ComplexConjugate

variable {ι κ : Type*} [Fintype κ] {S : Finset ι} {F : ι → κ → ℂ} {N D : ℝ}

theorem dual_estimate (hD : 0 ≤ D) (hc : S.card * D ≤ N)
    (hdiag : ∀ i ∈ S, ‖∑ k, F i k * conj (F i k)‖ ≤ N)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ k, F i k * conj (F j k)‖ ≤ D)
    (a : ι → ℂ) :
    (∑ k, ‖∑ i ∈ S, a i * F i k‖^2) ≤ 2*N * ∑ i ∈ S, ‖a i‖^2 := by
  classical
  let U := fun i j => a i * conj (a j) * ∑ k, F i k * conj (F j k)
  have expand : (∑ k, ‖∑ i ∈ S, a i * F i k‖^2) = ∑ i ∈ S, ∑ j ∈ S, (U i j).re := by
    have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [he,map_sum,map_mul,sum_mul_sum,Complex.re_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold U
    rw [mul_sum,Complex.re_sum]
    apply sum_congr rfl
    intro k _
    congr 1; ring
  have cross (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (U i j).re ≤
      (if j = i then N * ‖a i‖^2 else 0) + D * (‖a i‖ * ‖a j‖) := by
    apply (Complex.re_le_norm _).trans
    unfold U
    rw [norm_mul,norm_mul,Complex.norm_conj]
    by_cases hij : j = i
    · subst j
      rw [ite_eq_left rfl,sq,mul_comm N]
      exact (mul_le_mul_of_nonneg_left (hdiag i hi) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hij,zero_add,mul_comm D]
      exact mul_le_mul_of_nonneg_left (hoff i hi j hj (Ne.symm hij)) (by positivity)
  rw [expand]
  apply (sum_le_sum (fun i hi => sum_le_sum (cross i hi))).trans
  have hsum (i) (hi : i ∈ S) :
      (∑ j ∈ S, ((if j = i then N * ‖a i‖^2 else 0) + D * (‖a i‖ * ‖a j‖))) =
      N * ‖a i‖^2 + D * (‖a i‖ * ∑ j ∈ S, ‖a j‖) := by
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hi, ← mul_sum,← mul_sum]
  rw [sum_congr rfl hsum,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← sq]
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have h2 := mul_le_mul_of_nonneg_left cs hD
  have h3 := mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ i ∈ S, ‖a i‖^2 by positivity)
  linarith

theorem gram_bound (hD : 0 ≤ D) (hc : S.card * D ≤ N)
    (hdiag : ∀ i ∈ S, ‖∑ k, F i k * conj (F i k)‖ ≤ N)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ k, F i k * conj (F j k)‖ ≤ D)
    (c : κ → ℂ) :
    (∑ i ∈ S, ‖∑ k, c k * F i k‖^2) ≤ 2*N * ∑ k, ‖c k‖^2 := by
  let a i := ∑ k, c k * F i k
  let d k := ∑ i ∈ S, conj (a i) * F i k
  let X := ∑ i ∈ S, ‖a i‖^2
  have he : X = (∑ k, c k * d k).re := by
    unfold d
    simp only [mul_sum]
    rw [sum_comm,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    have eq : (∑ k, c k * (conj (a i) * F i k)) = a i * conj (a i) := by
      conv => rhs; lhs; unfold a
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    rw [eq,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hbound : X ≤ ∑ k, ‖c k‖ * ‖d k‖ := by
    rw [he]
    apply (Complex.re_le_norm _).trans
    simpa only [norm_mul] using norm_sum_le univ (fun k => c k * d k)
  have hd : (∑ k, ‖d k‖^2) ≤ 2*N * X := by
    simpa only [Complex.norm_conj] using dual_estimate hD hc hdiag hoff (fun i => conj (a i))
  have h0 : 0 ≤ X := by unfold X; positivity
  have hN : 0 ≤ N := le_trans (by positivity) hc
  change X ≤ _
  by_cases h : X = 0
  · rw [h]; positivity
  have hcs := (pow_le_pow_left₀ h0 hbound 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ (fun k => ‖c k‖) (fun k => ‖d k‖)).trans
      (mul_le_mul_of_nonneg_left hd (by positivity)))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne h0 (Ne.symm h))
  linarith

end Niceness.Audit.Joint.Perm
