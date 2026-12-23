import ManyScalar

/-! # Simultaneous scalar expansion without coefficient loss -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint

variable {X : Type} [Fintype X]

theorem vanishes_sum {k : ℕ} (p : X → ℤ → ℝ) (h : ∀ i, Vanishes k (p i)) :
    Vanishes k (fun z => ∑ i, p i z) := by
  induction k generalizing p with
  | zero =>
    simp only [Vanishes] at *
    simp [h]
  | succ k ih =>
    simp only [Vanishes] at *
    intro u v
    convert ih (fun i => diff (p i) u v) (fun i => h i u v) using 1
    funext z
    simp only [diff,sum_sub_distrib]

theorem scalar_product {A : X → ℤ → ℂ} (h : ∀ i, Scalar 1 (A i)) :
    Scalar 1 (fun z => ∏ i, A i z) := by
  classical
  unfold Scalar at h
  choose I hI c p hc hp he using h
  let inst : ∀ i, Fintype (I i) := hI
  refine ⟨∀ i, I i,inferInstance,fun j => ∏ i, c i (j i),
    fun j z => ∑ i, p i (j i) z,?_,fun _ => vanishes_sum _ (fun _ => hp _ _),?_⟩
  · have bound : (∏ i, ∑ j, ‖c i j‖) ≤ 1 :=
      prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) (fun i _ => hc i)
    simpa only [norm_prod,Fintype.prod_sum] using bound
  intro z
  simp only [he,Fintype.prod_sum,prod_mul_distrib,wave_sum]

end Niceness.Audit.Many
