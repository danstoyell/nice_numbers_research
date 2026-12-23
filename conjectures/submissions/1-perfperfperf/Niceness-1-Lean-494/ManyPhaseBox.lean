import ManyInverse
import ManyPathLaw

/-! # Evaluating the sparse linear coefficient on the centered path -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl Progression AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {I : Type} [Fintype I]

def sparsePhase (β P : ℝ) (A B C : I → ℝ) (t : I → ℤ) (z : ℝ) :=
  β*z + ∑ i, (B i * (A i + P*(z+t i))^2 + C i * (A i + P*(z+t i))^3)

def sparseLinear (β P : ℝ) (A B C : I → ℝ) (t : I → ℤ) :=
  β + ∑ i, (2*P*B i*(A i+P*t i) + 3*P*C i*(A i+P*t i)^2)

theorem sparse_poly (β P : ℝ) (A B C : I → ℝ) (t : I → ℤ) :
    ∃ a c u : ℝ, sparsePhase β P A B C t = poly a c (sparseLinear β P A B C t) u := by
  refine ⟨∑ i, C i*P^3,∑ i, (B i*P^2 + 3*P^2*C i*(A i+P*t i)),
    ∑ i, (B i*(A i+P*t i)^2 + C i*(A i+P*t i)^3),?_⟩
  funext z
  simp only [sparsePhase,poly,sparseLinear,add_mul,sum_mul]
  rw [show ∀ a b c d x : ℝ, a+b+(x+c)+d = x+(a+b+c+d) from by intros;ring]
  simp only [←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem sparse_along (β P : ℝ) (A B C : I → ℝ) : Along (sparseLinear β P A B C) := by
  intro x u
  refine ⟨∑ i, 3*P^3*C i*(u i:ℝ)^2,∑ i,
    (2*P^2*B i*(u i:ℝ) + 6*P^2*C i*(u i:ℝ)*(A i+P*x i)),?_⟩
  intro n
  simp only [quadratic,sparseLinear,Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,sum_mul]
  rw [show ∀ a b c x : ℝ, a+b+(x+c) = x+(a+b+c) from by intros;ring]
  simp only [←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def sparseMean (R : ℕ) (β P : ℝ) (A B C : I → ℝ) (t : I → ℤ) :=
  ‖∑ z ∈ range R, Niceness.C3.turnZ (sparsePhase β P A B C t z)‖ / R

theorem sparse_cap (R : ℕ) (β P : ℝ) (A B C : I → ℝ) (t : I → ℤ) :
    sparseMean R β P A B C t ≤ 1 := by
  unfold sparseMean
  by_cases h : R = 0
  · simp [h]
  rw [div_le_one (by positivity)]
  exact segment_unit (f := fun n => Niceness.C3.turnZ (sparsePhase β P A B C t n))
    (by simp [Niceness.C3.turn_norm]) _

theorem sparse_detect {K : ℝ} {R : ℕ} (hk : 100 ≤ K) (hr : K^302 ≤ R)
    {β P : ℝ} {A B C : I → ℝ} {t : I → ℤ}
    (h : 1 ≤ K * sparseMean R β P A B C t) :
    Detected (K^302) (1/(R:ℝ)) (sparseLinear β P A B C t) := by
  have hp : 0 < K := by linarith
  have rp : 0 < (R:ℝ) := (pow_pos hp _).trans_le hr
  obtain ⟨a,c,u,e⟩ := sparse_poly β P A B C t
  rw [sparseMean,←mul_div_assoc,one_le_div rp,e] at h
  exact cubic_inverse hk hr h

end Niceness.Audit.Many
