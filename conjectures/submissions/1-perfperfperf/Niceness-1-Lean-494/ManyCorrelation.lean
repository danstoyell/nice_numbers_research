import ManyScalar
import CarryParseval
import PermAlphabet

/-!
# Finite scalar expansions for rational polynomial orbits
An ordinary or exceptional cutoff is a correlation of two interval
indicators on the finite grid. Its Fourier coefficient mass is at most one.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint Joint.Perm Carry
open scoped BigOperators ComplexConjugate

variable {M : ℕ} [NeZero M]

theorem corr_mass (f g : Fin M → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    (∑ k, ‖Carry.fourier f k * conj (Carry.fourier g k)‖) ≤ 1 := by
  have h (a : Fin M → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) : (∑ k, ‖Carry.fourier a k‖^2) ≤ 1 := by
    rw [parseval]
    exact expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (ha x)
  have bound : (∑ k, 2 * ‖Carry.fourier f k * conj (Carry.fourier g k)‖) ≤
      ∑ k, (‖Carry.fourier f k‖^2 + ‖Carry.fourier g k‖^2) := by
    apply sum_le_sum
    intro k _
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖Carry.fourier f k‖ - ‖Carry.fourier g k‖)]
  rw [←mul_sum,sum_add_distrib] at bound
  linarith [h f hf,h g hg]

theorem tone_neg (k x : Fin M) : Carry.tone k (-x) = conj (Carry.tone k x) := by
  apply mul_right_cancel₀ (show Carry.tone k x ≠ 0 from
    norm_ne_zero_iff.mp (by rw [Carry.tone_norm]; norm_num))
  rw [← tone_add,neg_add_cancel,mul_comm (conj _),Carry.cancel (Carry.tone_norm _ _)]
  simp [Carry.tone]

theorem corr_value (f g : Fin M → ℂ) (x : Fin M) :
    (𝔼 y, f (y+x) * conj (g y)) =
      ∑ k, Carry.fourier f k * conj (Carry.fourier g k) * conj (Carry.tone k x) := by
  have eq (k : Fin M) :
      Carry.fourier f k * conj (Carry.fourier g k) * conj (Carry.tone k x) =
      𝔼 y, 𝔼 z, f z * conj (g y) * Carry.tone k (z-(y+x)) := by
    rw [Carry.fourier,Carry.fourier,conj_mean,Fintype.expect_mul_expect,expect_comm,expect_mul]
    apply expect_congr rfl
    intro y _
    rw [expect_mul]
    apply expect_congr rfl
    intro z _
    rw [sub_eq_add_neg,tone_add,tone_neg,tone_add,map_mul,map_mul]
    ring
  simp_rw [eq,←expect_sum_comm,←mul_sum,sum_tone,sub_eq_zero]
  apply expect_congr rfl
  intro y _
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact (mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)).symm

end Niceness.Audit.Many
