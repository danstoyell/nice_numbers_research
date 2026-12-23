import PairedFourth

noncomputable section
namespace Niceness.Audit.Paired
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {P Q K Y R L S : ℕ} {U Z : ℕ → ℂ} {G : ℤ → ℂ} {y : ℝ}

def raw (Q N : ℕ) (U Z : ℕ → ℂ) (G : ℤ → ℂ) (ξ : ℝ) :=
  ∑ n ∈ range N, U (n%Q) * (Z n * turnZ (ξ*n) * G n)

theorem gap (hy : 0 < Y) (base : P = Y*K)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hz : ∀ i, ‖Z i‖ ≤ 1)
    (hg : ∀ n : ℕ, ‖G n‖ ≤ 1) (ξ : ℝ) (R Q : ℕ) :
    ‖raw Q (P*R) U Z G ξ - ∑ n ∈ range (P*R), U (n%Q) *
      signal Y (freezeAB Y (K*R) Z) ξ G n‖ ≤ 2*Y*(jumpsY (P*R) Z).card := by
  rw [base,mul_assoc,raw,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (freeze_errorAB hy (K*R) Z hz)
  apply sum_le_sum
  intro n _
  rw [signal,← mul_sub,← sub_mul,← sub_mul,norm_mul,norm_mul,norm_mul,turn_norm,mul_one]
  exact (mul_le_of_le_one_left (by positivity) (hu _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hg _))

theorem preliminary (hy : 0 < Y) (base : P = Y*K) (hq : 0 < Q) (hd : Y ∣ Q)
    (eq : P*R = Q*L) (hs : S ≤ L) (sp : 0<S)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hz : ∀ i, ‖Z i‖ ≤ 1)
    (hg : ∀ n : ℕ, ‖G n‖ ≤ 1) (ξ : ℝ) (yp : 0 ≤ y)
    (bound : meanBound P Q R S Y G (y^4)) :
    ‖raw Q (P*R) U Z G ξ‖ ≤ 2*Y*(jumpsY (P*R) Z).card + 3*P*R*y := by
  have e := gap hy base hu hz hg ξ R Q
  have f (i) (hi : K*R ≤ i) : freezeAB Y (K*R) Z i = 0 := ite_eq_right (not_lt.mpr hi)
  have t := two hy base hq hd eq hs sp hu (freeze_capAB Y _ Z hz) f ξ bound
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add e ?_
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  apply t.trans
  rw [show (3*P*R*y)^4 = 81*((P:ℝ)*R)^4*y^4 by ring]
  gcongr
  norm_num

end Niceness.Audit.Paired
#print axioms Niceness.Audit.Paired.preliminary
