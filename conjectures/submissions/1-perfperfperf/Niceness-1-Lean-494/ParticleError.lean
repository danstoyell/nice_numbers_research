import ParticleEdge

noncomputable section
namespace Niceness.Audit.Particle
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {b J M s U i : ℕ} {f : ℕ → ℂ} {x : ℝ}

theorem small (jp : 0<J) (bp : 0<b) (up : 0<U) (hi : i<J*b)
    (hx : ¬ edgeAD (1/U) x) (hf : ∀ i, ‖f i‖ ≤ 1) :
    Mid.weight (J*b) (J*b) i (x/b) * ‖sample J f i-get b f x‖ ≤
      50*((b:ℝ)*U)^2/(((J*b:ℕ):ℝ)*((J*b:ℕ):ℝ)) := by
  obtain ⟨p,hp⟩ := dir_nearAC (J*b) (i/((J*b:ℕ):ℝ)-x/b)
  by_cases h : |i/((J*b:ℕ):ℝ)-x/b-p| ≤ 1/(b*U:ℝ)
  · rw [agrees jp bp up hi hx p h,sub_self,norm_zero,mul_zero]
    positivity
  have e : dirAC (J*b) (i/((J*b:ℕ):ℝ)-x/b) ≤ 5*(b*U:ℝ) := by
    rw [← div_le_iff₀ (by positivity),div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (not_le.mp h).le (norm_nonneg _)).trans hp
  have d : ‖sample J f i-get b f x‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    exact (add_le_add (hf _) (hf _)).trans_eq (by norm_num)
  rw [Mid.weight,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e 2) d
    (norm_nonneg _) (by positivity)).trans_eq
  ring

theorem error (bp : 0<b) (bu : b ≤ U) (hx : ¬ edgeAD (1/U) x) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖soft (U^4) b f x-get b f x‖ ≤ 50/U := by
  have up := bp.trans_le bu
  let M := U^4*b
  have mp : 0<M := by unfold M; positivity
  have h : ∑ i ∈ range M, (Mid.weight M M i (x/b) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,partition mp mp le_rfl,Complex.ofReal_one]
  unfold soft blurX
  conv_lhs => rhs; rw [← one_mul (get b f x),← h,sum_mul]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _i ∈ range M, 50*((b:ℝ)*U)^2/((M:ℝ)*M))
  · apply sum_le_sum
    intro i hi
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ Mid.weight M M i (x/b) by unfold Mid.weight; positivity)]
    exact small (pow_pos up _) bp up (mem_range.mp hi) hx hf
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold M
  push_cast
  field_simp
  exact_mod_cast bu

end Niceness.Audit.Particle
