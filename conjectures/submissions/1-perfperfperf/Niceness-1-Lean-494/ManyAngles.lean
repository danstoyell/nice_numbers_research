import ManyPhaseBox
import Separation

/-! # Two candidate coefficients of the extrapolated sparse polynomial -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl

variable {I : Type} [Fintype I] {j : ℕ}

def angle (j : ℕ) (P T : ℝ) (a : ℤ) (x : ℕ) := (a:ℝ)*(j*P*(x:ℝ)^(j-1)/T)

def perturb (j : ℕ) (u B C : I → ℝ) :=
  if j = 2 then ∑ i, (B i + 3*C i*u i) else ∑ i, C i

def candidate (l j : ℕ) (P T : ℝ) (a : ℤ) (u B C : I → ℝ) :=
  l*P*((if l = j then (a:ℝ)/T else 0) + perturb l u B C)

def intercept (P : ℝ) (u B C : I → ℝ) :=
  ∑ i, (2*P*B i*u i+3*P*C i*(u i)^2)

theorem outer_polynomial (hj : j = 2 ∨ j = 3) (P T : ℝ) (a : ℤ) (u B C : I → ℝ) (x : ℕ) :
    sparseLinear (angle j P T a x) P (fun i => (x:ℝ)+u i) B C 0 =
    quadratic (candidate 3 j P T a u B C) (candidate 2 j P T a u B C)
      (intercept P u B C) x := by
  have e : (∑ i, (2*P*B i*((x:ℝ)+u i)+3*P*C i*((x:ℝ)+u i)^2)) =
      3*P*perturb 3 u B C*(x:ℝ)^2+2*P*perturb 2 u B C*x+intercept P u B C := by
    simp only [perturb,intercept,show (3:ℕ) ≠ 2 by decide,ite_true,ite_false,mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp only [sparseLinear,Pi.zero_apply,Int.cast_zero,mul_zero,add_zero,e]
  rcases hj with rfl|rfl <;> norm_num [quadratic,candidate,angle] <;> ring

theorem separated_test {K E T P M θ : ℝ} {a : ℤ} {q : ℕ}
    (ha : a ≠ 0) (hq : 0 < q) (hu : (q:ℝ) ≤ K) (hj : j = 2 ∨ j = 3)
    (hP : 0 < P) (hT : 0 < T) (hM : 0 < M)
    (hscale : 2*E*T < P*M) (hsmall : 6*K*P*(|(a:ℝ)|/T+|θ|) < 1)
    (hstrip : |θ| ≤ 1/(2*T) ∨ ∃ (d : ℕ) (U : ℝ) (z : ℤ),
      a.natAbs < d ∧ 0 < U ∧ T = d*U ∧ θ = (z:ℝ)/U) :
    ¬ JointHeight.NearInteger (q*(j*P*((a:ℝ)/T+θ))) (E/M) := by
  rintro ⟨n,hn⟩
  have hlow : 1 ≤ (q:ℝ)*j := by
    exact_mod_cast (show 1 ≤ q*j from Nat.mul_pos hq (by omega))
  have hhigh : (q:ℝ)*j ≤ 3*K := by
    rw [mul_comm]
    exact mul_le_mul (by exact_mod_cast (show j ≤ 3 by omega)) hu (by positivity) (by norm_num)
  have hsmall' : 2*((q:ℝ)*j)*P*(|(a:ℝ)|/T+|θ|) < 1 := by
    apply lt_of_le_of_lt _ hsmall
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hP.le
    linarith
  rw [←mul_assoc,←mul_assoc] at hn
  exact (strip_frequency_separation ha hlow hP hT hM hscale hsmall' hstrip n).not_ge hn

end Niceness.Audit.Many
