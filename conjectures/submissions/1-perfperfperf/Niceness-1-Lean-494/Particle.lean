import AuxDistribution

/-! Fourier expansion of a smoothed digit, with an absolute sum logarithmic in the smoothing order. -/
noncomputable section
namespace Niceness.Audit.Particle
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {b J M s : ℕ}

def tone (M j k : ℕ) := j/(M:ℝ) - k/(M:ℝ)

theorem partition_sum (mp : 0<M) (hh : 0<J) (hj : J ≤ M) (k : ℕ) :
    ∑ i ∈ range M, (1/(M:ℝ))*fejAB J (tone M i k) = 1 := by
  apply Eq.trans _ (partition mp hh hj (k/(M:ℝ)))
  apply sum_congr rfl
  intro i _
  unfold tone fejAB Mid.weight ray
  ring

theorem kernel (jp : 0<J) (hj : J ≤ M) (hs : J ≤ 2^s) (k : ℕ) :
    ∑ i ∈ range M, (1/(M:ℝ))*dirAC J (tone M i k) ≤ 1280*((s:ℝ)+1) := by
  simpa using dir_sumAC jp hs (range M) (fun i => tone M i k) (fun _ => 1/(M:ℝ))
    (fun _ _ => by positivity) (by norm_num : (0:ℝ) ≤ 1)
    (fun _ hp hm => (partition_sum (jp.trans_le hj) hp (hm.trans hj) k).le)

def coeff (M : ℕ) (f : ℕ → ℂ) (j k : ℕ) :=
  (∑ i ∈ range M, turnZ (i*tone M j k)*f i) / ((M:ℂ)*M)

theorem formula (M : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    blurX M M f x = ∑ k ∈ range M, ∑ j ∈ range M,
      coeff M f j k * turnZ (((k:ℝ)-j)*x) := by
  simp only [blurX,weight_series,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold coeff
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show ((j:ℝ)-k)*(i*(M:ℝ)⁻¹)=i*tone M j k by unfold tone;ring]
  ring

end Niceness.Audit.Particle
