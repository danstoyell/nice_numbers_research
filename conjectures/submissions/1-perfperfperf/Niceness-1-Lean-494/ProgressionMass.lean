import ProgressionPoint
import ProgressionPacket

/-! # Summing the three variable terms of the pointwise estimate -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid Upper
open scoped Classical

variable {M K J G : ℕ} {τ E : ℝ} {ι : Type} {I : Finset ι}
  {Q u v z : ℝ}

def fees (R H k d : ℕ) (u : ℝ) :=
  (2:ℝ)^(k+d) * (4*(ends d H (k*H) + u)/R) + terminal R H k d

theorem price_sum (V Z : ι → ℝ) (n : ℕ)
    (tp : 0 < τ) (ep : 0 ≤ E) (mass : (I.card:ℝ) ≤ Q)
    (target : ∑ i ∈ I, V i ≤ Q*v) (freqs : ∑ i ∈ I, Z i ≤ Q*z) :
    ∑ i ∈ I, price M K J G n τ E (V i) (Z i) ≤ Q * price M K J G n τ E v z := by
  have e : 0 ≤ drift M J G E := by unfold drift; positivity
  unfold price
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  rw [mul_add Q,mul_add Q,mul_left_comm Q (√_),mul_left_comm Q (1+_),mul_add Q,
    mul_left_comm Q (2*(J:ℝ)),mul_left_comm Q ((2:ℝ)^n),mul_left_comm Q (n:ℝ)]
  gcongr

theorem fees_sum (R H k d : ℕ) (U : ι → ℝ)
    (mass : (I.card:ℝ) ≤ Q) (edges : ∑ i ∈ I, U i ≤ Q*u) :
    ∑ i ∈ I, fees R H k d (U i) ≤ Q * fees R H k d u := by
  have e : 0 ≤ ends d H (k*H) := by unfold ends; positivity
  have a := Many.endpoint_nonneg k
  have b : 0 ≤ terminal R H k d := by unfold terminal; positivity
  unfold fees
  simp only [sum_add_distrib,←mul_sum,←sum_div,sum_const,nsmul_eq_mul]
  rw [mul_add Q,mul_left_comm Q ((2:ℝ)^(k+d)),←mul_div_assoc Q,mul_left_comm Q (4:ℝ),mul_add Q]
  gcongr

end Niceness.Audit.Progression
