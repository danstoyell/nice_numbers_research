import UpperMass
import BucketKernel

/-! Controlling the weight on a short translated interval. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper

variable {R P W c m d z : ℕ}

theorem remainder (h : Cell R P W c) (hz : z ≤ R) :
    3*(c:ℝ)*z*(z + (R:ℝ)^23*c)/P ≤ 1/(R:ℝ)^74 := by
  have rp := h.rp
  have pp := h.pp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have a : z+R^23*c ≤ R^149 := by
    have b : R^23*c ≤ R^148 := by
      apply (Nat.mul_le_mul_left (R^23) h.high).trans
      rw [← pow_add]
    have e : R ≤ R^148 := Nat.le_self_pow (by decide) _
    have v := Nat.mul_le_mul_left (R^148) (show 2 ≤ R by linarith [h.large])
    rw [show R^149 = R^148*R by exact pow_succ _ _]
    omega
  have b : 3*c*z*(z+R^23*c)*R^74 ≤ P := by
    calc
      _ ≤ R*R^125*R*R^149*R^74 := by
        have : 3 ≤ R := by linarith [h.large]
        have := h.high
        gcongr
      _ = R^350 := by ring
      _ ≤ _ := (h.grow (by decide : 350 ≤ 20000)).trans h.plarge
  exact_mod_cast b

theorem phase_step (h : Cell R P W (m*d)) (p i z : ℕ) (a : ℤ) :
    phaseDiff R P (m*d) p (i+z) - phaseDiff R P (m*d) p i - (↑(-(a*d*z:ℤ)):ℝ) =
      -(d:ℝ)*z*(6*m*((p+i:ℕ):ℝ)/P-a) -
        3*((m*d:ℕ):ℝ)*z*(z + (R:ℝ)^23*((m*d:ℕ):ℝ))/P := by
  have pp := h.pp
  have rp := h.rp
  unfold phaseDiff phaseBase
  push_cast
  field_simp
  ring

theorem drift (h : Cell R P W (m*d)) (rl : 1000 ≤ R)
    (hd : d ≤ R^25) (hz : z ≤ R) (p i : ℕ)
    (ha : ∃ a : ℤ, |6*(m:ℝ)*((p+i:ℕ):ℝ)/P-a| ≤ 2/(R:ℝ)^100) :
    |weight R P (m*d) p (i+z)-weight R P (m*d) p i| ≤ 1/(R:ℝ) := by
  have rp := h.rp
  obtain ⟨a,ha⟩ := ha
  apply (lip h.jp _ _ (-(a*d*z:ℤ))).trans
  rw [phase_step h]
  have t : |-(d:ℝ)*z*(6*m*((p+i:ℕ):ℝ)/P-a)| ≤ 2/(R:ℝ)^74 := by
    rw [abs_mul,abs_mul,abs_neg,Nat.abs_cast,Nat.abs_cast]
    calc
      _ ≤ (R:ℝ)^25*R*(2/(R:ℝ)^100) := by
        have hd' : (d:ℝ) ≤ (R:ℝ)^25 := by exact_mod_cast hd
        gcongr
      _ = _ := by field_simp
  have u := remainder h hz
  apply (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add t ((abs_of_nonneg (by positivity)).le.trans u)))
    (by positivity : 0 ≤ 32*(modes R:ℝ)^2)).trans
  have hr : (96:ℝ) ≤ (R:ℝ)^25 := by
    exact_mod_cast (show 96 ≤ R by omega).trans (Nat.le_self_pow (by decide) R)
  unfold modes
  push_cast
  field_simp
  linarith

end Niceness.Audit.Bucket
