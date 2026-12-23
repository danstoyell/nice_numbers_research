import ManyPhase
import ManyDirections

/-! # Finite Fourier expansions of common scalar factors
All cutoffs may first be multiplied. The cost after taking roots is the
initial coefficient norm independently of the number of differences.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint Row
open scoped BigOperators ComplexConjugate

def Scalar (C : ℝ) (A : ℤ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (p : I → ℤ → ℝ),
    (∑ i, ‖c i‖) ≤ C ∧ (∀ i, Vanishes 4 (p i)) ∧ ∀ z, A z = ∑ i, c i * wave (p i z)

variable {A : ℤ → ℂ} {C : ℝ}

theorem Scalar.from_polynomials {I : Type} [Fintype I] (c : I → ℂ)
    (p : I → Polynomial ℝ) (hc : (∑ i, ‖c i‖) ≤ C)
    (hp : ∀ i, (p i).natDegree ≤ 3) (he : ∀ z, A z = ∑ i, c i * wave ((p i).eval (z:ℝ))) :
    Scalar C A :=
  ⟨I,inferInstance,c,fun i z => (p i).eval (z:ℝ),hc,fun i => cubic _ (hp i),he⟩

theorem Scalar.derivative (h : Scalar C A) (u v : ℤ) :
    Scalar (C^2) (fun z => A (z+u) * conj (A (z+v))) := by
  obtain ⟨I,_,c,p,hc,hp,he⟩ := h
  refine ⟨I × I,inferInstance,fun i => c i.1 * conj (c i.2),
    fun i z => p i.1 (z+u) - p i.2 (z+v),?_,
    fun i => ((hp i.1).translate u).sub ((hp i.2).translate v),?_⟩
  · have hsq := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hc 2
    simpa only [sq,sum_mul_sum,Fintype.sum_prod_type,norm_mul,Complex.norm_conj] using hsq
  intro z
  simp only [he,map_sum,map_mul,Joint.Perm.wave_star,sum_mul_sum,Fintype.sum_prod_type,sub_eq_add_neg,wave_add]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def attach (A : ℤ → ℂ) (F : Unit → ℤ → ℂ) : Unit → ℤ → ℂ :=
  fun a z => A z * F a z

theorem attach_deriv (A : ℤ → ℂ) (F : Unit → ℤ → ℂ) (u v : ℤ) :
    Row.deriv (attach A F) u v = attach (fun z => A (z+u) * conj (A (z+v))) (Row.deriv F u v) := by
  funext a z
  simp only [Row.deriv,attach,map_mul]
  ring

variable {U : Type} [Fintype U] [Nonempty U] {R M : ℕ} {h : U → ℤ}
    {S : Set ℤ} {F : Unit → ℤ → ℂ}

theorem scalar_zero (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (ha : Scalar C A) (hF : Mask F S) :
    envelope R M h 0 (attach A F) ≤ C * envelope R M h 4 F := by
  obtain ⟨I,_,c,p,hc,hp,he⟩ := ha
  have eq (a : Unit) (z : ℤ) : attach A F a z = ∑ i, c i * spin (p i) F a z := by
    simp only [attach,he,sum_mul,spin,mul_assoc]
  rw [envelope]
  simp_rw [eq,expect_sum_comm,←mul_expect]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (envelope_nonneg _ _ _ _ _))
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (phase_zero hR hh (hp i) hF) (norm_nonneg _)

theorem scalar_bound (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (k : ℕ) (hC : 1 ≤ C) (ha : Scalar C A) (hF : Mask F S) :
    envelope R M h k (attach A F) ≤ C * envelope R M h (4+k) F := by
  induction k generalizing C A F S with
  | zero => exact scalar_zero hR hh ha hF
  | succ k ih =>
    rw [envelope,show 4+(k+1) = (4+k)+1 by omega,envelope]
    have hC₀ := zero_le_one.trans hC
    conv => rhs; lhs; rw [←Real.sqrt_sq hC₀]
    rw [←Real.sqrt_mul (sq_nonneg C)]
    apply Real.sqrt_le_sqrt
    rw [mul_add,mul_expect]
    apply add_le_add
    · apply expect_le_expect
      intro u _
      rw [mul_expect]
      apply expect_le_expect
      intro v _
      rw [attach_deriv]
      exact ih (one_le_pow₀ hC) (ha.derivative _ _) (hF.deriv_mask _ _)
    · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)

end Niceness.Audit.Many
