import Particle

noncomputable section
namespace Niceness.Audit.Particle
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {b J M s : ℕ} {f : ℕ → ℂ}

def sample (J : ℕ) (f : ℕ → ℂ) (i : ℕ) := f (i/J)

theorem one (jp : 0<J) (hf : ∀ i, ‖f i‖ ≤ 1) (j k b : ℕ) :
    ‖coeff (J*b) (sample J f) j k‖ ≤
      (b:ℝ)/(J*b:ℕ)*(1/((J*b:ℕ):ℝ)*dirAC J (tone (J*b) j k)) := by
  let t := tone (J*b) j k
  have e (a : ℕ) :
      (∑ i ∈ range J, turnZ (((J*a+i:ℕ):ℝ)*t)*sample J f (J*a+i)) =
        turnZ (((J*a:ℕ):ℝ)*t)* (∑ i ∈ range J, turnZ (i*t))*f a := by
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    have z : (J*a+i)/J=a := by
      rw [add_comm,Nat.add_mul_div_left _ _ jp,Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
    rw [sample,z,Nat.cast_add,add_mul,turn_add]
  rw [coeff,complex_blocks,norm_div,norm_mul,Complex.norm_natCast]
  unfold t at e
  simp_rw [e]
  have l := norm_sum_le (range b)
    (fun a => turnZ (((J*a:ℕ):ℝ)*t)* (∑ i ∈ range J, turnZ (i*t))*f a)
  apply (div_le_div_of_nonneg_right l (by positivity)).trans
  simp only [norm_mul,turn_norm,one_mul]
  apply (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => mul_le_of_le_one_right (norm_nonneg _) (hf i))) (by positivity)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold dirAC t
  ring

theorem mass (jp : 0<J) (bp : 0<b) (hs : J*b ≤ 2^s) (hf : ∀ i, ‖f i‖ ≤ 1) :
    (∑ k ∈ range (J*b), ∑ j ∈ range (J*b),
      ‖coeff (J*b) (sample J f) j k‖) ≤ b*(1280*((s:ℝ)+1)) := by
  have mp := Nat.mul_pos jp bp
  have jm := Nat.le_mul_of_pos_right J bp
  have e (k : ℕ) := kernel jp jm (jm.trans hs) k
  apply le_trans (b:=∑ _ ∈ range (J*b),
    (b:ℝ)/((J*b:ℕ):ℝ)*(1280*((s:ℝ)+1)))
  · apply sum_le_sum
    intro k _
    apply (sum_le_sum fun j _ => one jp hf j k b).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (e k) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

end Niceness.Audit.Particle
