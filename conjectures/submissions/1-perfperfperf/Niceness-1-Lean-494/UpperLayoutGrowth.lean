import UpperLayoutScale

/-! The integer grid dominates every fixed exponential rate. -/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Real

theorem growth {D : ℝ} (dp : 0<D) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b → ∀ {g t : ℕ}, Scale (rootLen b) g t →
      exp (D*b) ≤ ((b^t:ℕ):ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (D*2000000001))
  refine ⟨N,?_⟩
  intro b hb g t l
  have e : exp (D*2000000001) ≤ (b:ℝ) := hN.le.trans (Nat.cast_le.mpr hb)
  have a : b ≤ 2000000001*t := by
    have := l.enough
    have := l.tp
    unfold rootLen at *
    omega
  rw [Nat.cast_pow]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le e t)
  rw [← exp_nat_mul,exp_le_exp]
  have c : (b:ℝ) ≤ 2000000001*t := by exact_mod_cast a
  exact (mul_le_mul_of_nonneg_left c dp.le).trans_eq (by ring)

end Niceness.Audit.UpperLayout
