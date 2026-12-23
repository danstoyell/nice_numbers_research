import ProgressionMass
import UpperSlopeMean

/-! # A common list length and a common allowance suffice on retained rows -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {M K J G R L H k d : ℕ} {τ E : ℝ} {ι : Type} {I : Finset ι}
  {Q u v z C η : ℝ}

def RowBound (K L M R H J G k d : ℕ) (τ E C v u r : ℝ)
    (α : ℝ) (F : ℤ → ℂ) :=
  ∃ ps : List LawAE, ps.length = k+d ∧ (∀ p ∈ ps, Spread (K*L) τ p) ∧
    (∀ p ∈ ps, ∀ u ∈ p.support, |u| ≤ ((K*L*H:ℕ):ℤ)) ∧
    r^(2^(k+d)) ≤ C^(2^(k+d)) *
      (price M K J G (k+d) τ E v (total R J α ps F) + fees R (K*L*H) k d u)

def Cancellation (K L H R J n : ℕ) (τ : ℝ) (I : Finset ι) (α : ι → ℝ)
    (F : ι → ℤ → ℂ) (error : ℝ) :=
  ∀ ps : ι → List LawAE,
    (∀ i ∈ I, (ps i).length = n) → (∀ i ∈ I, ∀ p ∈ ps i, Spread (K*L) τ p) →
    (∀ i ∈ I, ∀ p ∈ ps i, ∀ u ∈ p.support, |u| ≤ ((K*L*H:ℕ):ℤ)) →
    ∑ i ∈ I, total R J (α i) (ps i) (F i) ≤ error

theorem first_moment {n : ℕ} (hp : 0 < n) {r : ι → ℝ} (hr : ∀ i ∈ I, 0 ≤ r i)
    (ep : 0 < η) (mass : (I.card:ℝ) ≤ Q) (bound : ∑ i ∈ I, r i ^ n ≤ Q*η^n) :
    ∑ i ∈ I, r i ≤ Q*(2*η) := by
  apply le_of_mul_le_mul_left _ (pow_pos ep n)
  rw [mul_sum]
  apply (sum_le_sum (s:=I) fun i hi => UpperSlope.threshold ep (hr i hi) hp).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right mass (by positivity))
    (mul_le_mul_of_nonneg_left bound ep.le)).trans_eq (by ring)

theorem aggregate {U V α r : ι → ℝ} {F : ι → ℤ → ℂ}
    (hp : 0 < η) (tp : 0 < τ) (ep : 0 ≤ E) (cp : 0 ≤ C)
    (mass : (I.card:ℝ) ≤ Q) (hr : ∀ i ∈ I, 0 ≤ r i)
    (h : ∀ i ∈ I, RowBound K L M R H J G k d τ E C (V i) (U i) (r i) (α i) (F i))
    (target : ∑ i ∈ I, V i ≤ Q*v) (edges : ∑ i ∈ I, U i ≤ Q*u)
    (cancel : Cancellation K L H R J (k+d) τ I α F (Q*z))
    (small : C^(2^(k+d)) * (price M K J G (k+d) τ E v z + fees R (K*L*H) k d u) ≤ η^(2^(k+d))) :
    ∑ i ∈ I, r i ≤ Q*(2*η) := by
  unfold RowBound at h
  choose! ps hs hg hshort hb using h
  have he := cancel ps hs hg hshort
  apply first_moment (by positivity : 0 < (2:ℕ)^(k+d)) hr hp mass
  apply (sum_le_sum hb).trans
  rw [←mul_sum,sum_add_distrib]
  have a := price_sum (M:=M) (K:=K) (J:=J) (G:=G) V
    (fun i => total R J (α i) (ps i) (F i)) (k+d) tp ep mass target he
  have b := fees_sum R (K*L*H) k d U mass edges
  apply (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity : (0:ℝ)≤C^(2^(k+d)))).trans
  rw [←mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left small ((Nat.cast_nonneg _).trans mass)

end Niceness.Audit.Progression
