import ProgressionAverage
import ProgressionBias

/-! # The sparse Fourier error after arbitrarily many directions -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R J M G : ℕ} [NeZero M] {X : ℤ} {E : ℝ} {F : ℤ → ℂ} {A : ZMod M → ℂ}

theorem single (rp : 0 < R) (jp : 0 < J) (jm : J ≤ M) (gp : 0 < G) (ep : 0 ≤ E)
    (clean : Clean R J (X/M) E) (hf : unitAE F) (ha : boundedAE A) (s : ZMod M) :
    rawAE R (orbit (slopeAF M X) F A s) ≤ ‖meanAE A‖ +
      (1+varAE 1 A) * (drift M J G E + 2*J*sumFreq R J (X/M) F) := by
  have a := separate rp jp jm gp ep clean hf (A:=fun t => A (t+s)) (fun _ => ha _)
  rw [deviation,mean_shiftAE,var_shiftAE] at a
  have b : ‖meanAE A * (∑ z ∈ range R, F z)‖ ≤ ‖meanAE A‖*R := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s:=range R) fun i _ => hf i)
  unfold rawAE orbit
  apply (div_le_iff₀ (by positivity : (0:ℝ)<R)).mpr
  apply (Complex.re_le_norm _).trans
  apply (norm_le_norm_sub_add _ (meanAE A * (∑ z ∈ range R, F z))).trans
  exact (add_le_add a b).trans_eq (by ring)

theorem after (rp : 0 < R) (jp : 0 < J) (jm : J ≤ M) (gp : 0 < G) (ep : 0 ≤ E)
    (clean : Clean R J (X/M) E) (hf : unitAE F) (ha : boundedAE A) (s : ZMod M)
    (ps : List LawAE) :
    cubeAE R ps (orbit (slopeAF M X) F A s) ≤ center (slopeAF M X) ps A +
      (1+2^ps.length*varAE 1 A) * (drift M J G E + 2*J*total R J (X/M) ps F) := by
  induction ps generalizing F A s with
  | nil =>
    simp only [cubeAE,center,List.length_nil,pow_zero,one_mul,total,sparse,atEnd]
    exact single rp jp jm gp ep clean hf ha s
  | cons p ps ih =>
    rw [cubeAE,center,total_step,←avg_mul,←p.const (drift M J G E),←p.add,←avg_mul,←p.add]
    apply p.mono
    intro i j _ _
    let u : ShiftAE := (i,j)
    rw [orbit_pair]
    apply (ih (hf.pair u) (ha.diff _) _).trans
    apply add_le_add le_rfl
    have hn := total_nonneg R J (X/M) ps (pairAE u F)
    apply mul_le_mul_of_nonneg_right _ (by unfold drift; positivity)
    rw [List.length_cons,pow_succ,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (offset_diffAE ha 1 0 _) (by positivity))

end Niceness.Audit.Progression
