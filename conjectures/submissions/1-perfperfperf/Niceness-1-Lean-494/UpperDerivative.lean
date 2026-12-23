import CarryCauchy

/-!
# The extra direction from a pair of translates

Averaging over the relative displacement adds one direction to the
cube. The square root in the linear-window estimate costs one use of
Cauchy–Schwarz.
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real Carry
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem derivative_mean (s : ℕ) (f : G → ℂ) :
    Dual.cubeMean (s+1) f = 𝔼 u, Dual.cubeMean s (diff u f) := by
  unfold Dual.cubeMean
  conv => rhs; rw [expect_comm]
  apply expect_congr rfl
  intro x _
  let e := Fin.consEquiv (fun _ : Fin (s+1) => G)
  rw [← Fintype.expect_equiv e
    (fun w => ∏ A : Face (s+1), Dual.vertex f x (e w) A) _ (fun _ => rfl),
      ← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro h _
  apply expect_congr rfl
  intro k _
  change (∏ A : Face (s+1), Dual.vertex f x (Fin.cons h k) A) = _
  rw [Dual.split_cube,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro A _
  unfold Dual.vertex
  split <;> simp [diff, add_right_comm x _ h]

theorem derivative_power (s : ℕ) (f : G → ℂ) :
    Dual.cubePower (s+1) f = 𝔼 u, Dual.cubePower s (diff u f) := by
  rw [Dual.cubePower,derivative_mean,Complex.re_expect]
  rfl

theorem norm_pos {s : ℕ} (hs : 0 < s) (f : G → ℂ) : 0 ≤ Dual.gowersNorm s f :=
  Real.rpow_nonneg (Dual.cubePower_nonneg hs _) _

def cost (s : ℕ) (f : G → ℂ) (u : G) := (Dual.gowersNorm (s+1) (diff u f))^(2^s)

theorem cost_nonneg (s : ℕ) (f : G → ℂ) (u : G) : 0 ≤ cost s f u :=
  pow_nonneg (norm_pos (by omega) _) _

theorem derivative_bound (s : ℕ) (f : G → ℂ) :
    𝔼 u, cost s f u ≤ Dual.gowersNorm (s+2) f ^ (2^(s+1)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (pow_nonneg (norm_pos (by omega) _) _)
  apply (Circle.mean_sq _).trans
  have he (n : ℕ) (g : G → ℂ) :
      (Dual.gowersNorm (n+1) g ^ (2^n))^2 = Dual.cubePower (n+1) g := by
    rw [← pow_mul,← pow_succ]
    exact Dual.gowersNorm_pow (by omega) _
  simp only [cost,he]
  exact (derivative_power (s+1) f).symm.le

end Niceness.Audit.Upper
