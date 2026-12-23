import CarryDiff

/-!
# A rigidity estimate for derivatives

If all first differences are moderately close to one the mean is bounded
away from zero. A bound on all second differences then sharpens the first
bound, irrespective of the group size. Iterating this argument across a
cyclic generator avoids any loss proportional to the number of additions.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℂ} {ε δ : ℝ}

omit [Fintype G] in
theorem diff_cancel (hf : UnitMask f) (h x : G) : diff h f x * f (x+h) = f x := by
  rw [diff, mul_assoc, mul_comm (conj _), cancel (hf _), mul_one]

omit [Fintype G] in
theorem diff_norm (hf : UnitMask f) (h x : G) :
    ‖1-diff h f x‖ = ‖f (x+h)-f x‖ := by
  calc
    _ = ‖(1-diff h f x)*f (x+h)‖ := by rw [norm_mul, hf, mul_one]
    _ = _ := by rw [sub_mul, one_mul, diff_cancel hf]

theorem pairs (hf : UnitMask f) (h : Flat 1 ε f) :
    𝔼 x, 𝔼 y, ‖f y - f x‖ ≤ ε := by
  calc
    _ = 𝔼 x, 𝔼 k, ‖1 - diff k f x‖ := by
      simp_rw [diff_norm hf]
      apply expect_congr rfl
      intro x _
      exact (Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
    _ ≤ _ := by
      rw [expect_comm]
      exact expect_le univ_nonempty (fun k _ => h k)

theorem mean_lower (hf : UnitMask f) (h : Flat 1 ε f) : 1-ε ≤ ‖𝔼 x, f x‖ := by
  have hl (x : G) : 1 - ‖𝔼 y, f y‖ ≤ 𝔼 y, ‖f y - f x‖ := by
    have hp := norm_sub_norm_le (f x) (𝔼 y, f y)
    rw [hf, norm_sub_rev] at hp
    have eq : (𝔼 y, f y) - f x = 𝔼 y, (f y - f x) := by
      rw [expect_sub_distrib, Fintype.expect_const]
    rw [eq] at hp
    exact hp.trans (Circle.norm_average _)
  have hu := (le_expect univ_nonempty (fun x _ => hl x)).trans (pairs hf h)
  linarith

theorem derivative_control (hf : UnitMask f) (h : G) (x : G) :
    ‖1 - diff h f x‖ * ‖𝔼 y, f y‖ ≤ 𝔼 y, ‖diff h f y - diff h f x‖ := by
  have he : (1-diff h f x) * (𝔼 y, f y) =
      𝔼 y, (diff h f y - diff h f x) * f (y+h) := by
    simp_rw [sub_mul, diff_cancel hf, expect_sub_distrib, ← mul_expect, one_mul]
    rw [Fintype.expect_equiv (Equiv.addRight h) (fun y => f (y+h)) f (fun _ => rfl)]
  rw [← norm_mul, he]
  apply (Circle.norm_average _).trans_eq
  exact expect_congr rfl (fun y _ => by rw [norm_mul, hf, mul_one])

theorem rigid_one (hf : UnitMask f) (h1 : Flat 1 (1/2) f) (h2 : Flat 2 ε f) :
    Flat 1 (2*ε) f := by
  intro h
  have hb := mean_lower hf h1
  have h1' : (𝔼 x, ‖1 - diff h f x‖) * ‖𝔼 x, f x‖ ≤ ε := by
    rw [expect_mul]
    exact (expect_le_expect (fun x _ => derivative_control hf h x)).trans
      (pairs (diff_unit hf h) (h2 h))
  have hn : 0 ≤ 𝔼 x, ‖1 - diff h f x‖ := expect_nonneg (fun _ _ => norm_nonneg _)
  change 𝔼 x, ‖1 - diff h f x‖ ≤ 2*ε
  linarith [mul_le_mul_of_nonneg_left hb hn]

theorem rigid (n : ℕ) (hf : UnitMask f)
    (h1 : Flat (n+1) (1/2) f) (h2 : Flat (n+2) ε f) :
    Flat (n+1) (2*ε) f := by
  induction n generalizing f with
  | zero => exact rigid_one hf h1 h2
  | succ n ih => exact fun h => ih (diff_unit hf h) (h1 h) (h2 h)

theorem flat_up (n : ℕ) (hf : UnitMask f) (h : Flat n ε f) :
    Flat (n+1) (2*ε) f := by
  induction n generalizing f with
  | zero =>
    intro k
    change cost 0 (diff k f) ≤ _
    change cost 0 f ≤ ε at h
    have he := cost_mul 0 hf (rev (shift k f))
    rw [cost_rev, cost_shift] at he
    exact he.trans (by linarith)
  | succ n ih => exact fun k => ih (diff_unit hf k) (h k)

end Niceness.Audit.Carry
