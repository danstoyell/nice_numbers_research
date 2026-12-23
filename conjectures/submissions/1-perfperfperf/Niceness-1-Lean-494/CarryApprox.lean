import CarryCell
import CarryBoundary

/-! # Approximation in row norm by a coarse grid with boundedly many cells -/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {b s D J : ℕ} [NeZero b]

theorem stable {x y : ℕ} (h : Close D x y)
    (hl : D ≤ x % b) (hu : x % b + D < b) : y / b = x / b := by
  have hx := Nat.mod_add_div x b
  unfold Close at h
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos b), Nat.succ_mul, Nat.mul_comm (x/b) b]
    omega
  · rw [Nat.le_div_iff_mul_le (NeZero.pos b),Nat.mul_comm]
    omega

variable [NeZero J] {w z : Draw s b} {c : State s}

theorem same_state (hs : 2 ≤ s) (h : key J w = key J z) (hsmall : borders J c w < 2) :
    next z c = next w c := by
  have h0 : ∀ i, Safe (2 * mesh b J) (w.2 i) := by
    intro i
    by_contra he
    have h1 := single_le_sum (s := univ) (f := fun i => edge (2*mesh b J) (w.2 i))
      (fun i _ => edge_nonneg _ _) (mem_univ i)
    have h2 := sum_nonneg (s := univ) (fun A _ => edge_nonneg (radius s b J) (digit w c A))
    unfold borders at hsmall
    rw [edge, ite_eq_right he] at h1
    linarith
  funext A
  have hA : Safe (radius s b J) (digit w c A) := by
    by_contra he
    have h1 := single_le_sum (s := univ) (f := fun A => edge (radius s b J) (digit w c A))
      (fun A _ => edge_nonneg _ _) (mem_univ A)
    have h2 := sum_nonneg (s := univ) (fun i _ => edge_nonneg (2*mesh b J) (w.2 i))
    unfold borders at hsmall
    rw [edge, ite_eq_right he] at h1
    linarith
  have hcl := raw_close hs h h0 A
  refine stable (x := raw w A + c A) (y := raw z A + c A) (D := radius s b J) ?_ hA.1 hA.2
  unfold Close at *
  omega

def model {b : ℕ} [NeZero b] (J : ℕ) [NeZero J] (v : State s → ℂ) (c : State s) (K : Face s → Fin J) :=
  v (next (Function.invFun (key (s := s) (b := b) J) K) c)

theorem op_model (hs : 2 ≤ s) {f : Fin b → ℂ} (hf : Contour.Bounded f)
    {v : State s → ℂ} (hv : Cap v) (hc : legal c) :
    ‖op f v c - approx J f (model (b := b) J v c) c‖ ≤ 𝔼 w : Draw s b, borders J c w := by
  rw [op,approx, ← expect_sub_distrib]
  apply (Circle.norm_average _).trans
  apply expect_le_expect
  intro w _
  rw [← mul_sub, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (one_le hf c w)).trans
  let z := Function.invFun (key (s := s) (b := b) J) (key J w)
  change ‖v (next w c) - v (next z c)‖ ≤ _
  rcases lt_or_ge (borders J c w) 2 with he|he
  · have hk : key J w = key J z := Function.apply_invFun_apply.symm
    rw [same_state hs hk he,sub_self,norm_zero]
    exact add_nonneg (sum_nonneg fun _ _ => edge_nonneg _ _) (sum_nonneg fun _ _ => edge_nonneg _ _)
  · apply (norm_sub_le _ _).trans
    linarith [hv _ (next_legal (NeZero.pos b) w hc),hv _ (next_legal (NeZero.pos b) z hc)]

end Niceness.Audit.Carry
