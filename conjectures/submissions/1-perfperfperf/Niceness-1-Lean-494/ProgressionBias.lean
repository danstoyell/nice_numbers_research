import ProgressionTail
import ProgressionComplex

/-! # Finite Fourier separation of a target from the sparse product -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R J M G : ℕ} [NeZero M] {X : ℤ} {E : ℝ} {F : ℤ → ℂ}

def deviation (R : ℕ) (x : ℤ →+ ZMod M) (F : ℤ → ℂ) (A : ZMod M → ℂ) :=
  (∑ z ∈ range R, A (x z)*F z) - meanAE A * (∑ z ∈ range R, F z)

theorem cyclic_tail (rp : 0 < R) (jp : 0 < J) (jm : J ≤ M) (gp : 0 < G) (ep : 0 ≤ E)
    (clean : Clean R J (X/M) E) (hf : unitAE F)
    {i : ℕ} (hi : i ∈ (cyclicAE M).I) :
    ‖deviation R (slopeAF M X) F ((cyclicAE M).tail i)‖ ≤
      R*(drift M J G E + 2*J*sumFreq R J (X/M) F) := by
  have h := project_bias (w:=bitAG (residue M X) (startAG M i)) (F:=F)
    (fun _ hc => projected rp jp jm gp ep clean hc hf (start_leAG hi))
  rw [deviation,mean_tailAG hi]
  simp only [bit_tailAG]
  exact h

theorem expand (R : ℕ) (x : ℤ →+ ZMod M) (F : ℤ → ℂ) (A : ZMod M → ℂ) :
    ∑ i ∈ (cyclicAE M).I, (cyclicAE M).coeff A i * deviation R x F ((cyclicAE M).tail i) =
      deviation R x F A := by
  let c := cyclicAE M
  have hm : ∑ i ∈ c.I, c.coeff A i * meanAE (c.tail i) = meanAE A := by
    simp only [meanAE,←mul_div_assoc,←sum_div,mul_sum]
    rw [sum_comm]
    simp only [c.expand]
  simp only [deviation,mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul]
  rw [hm]
  congr 1
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,CycleAE.expand]

theorem separate (rp : 0 < R) (jp : 0 < J) (jm : J ≤ M) (gp : 0 < G) (ep : 0 ≤ E)
    (clean : Clean R J (X/M) E) (hf : unitAE F) {A : ZMod M → ℂ} (ha : boundedAE A) :
    ‖deviation R (slopeAF M X) F A‖ ≤
      (1+varAE 1 A) * (R*(drift M J G E + 2*J*sumFreq R J (X/M) F)) := by
  rw [← expand]
  have hn := sumFreq_pos R J (X/M) F
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ((cyclicAE M).mass ha)
    (by unfold drift;positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (cyclic_tail rp jp jm gp ep clean hf hi) (norm_nonneg _)

end Niceness.Audit.Progression
