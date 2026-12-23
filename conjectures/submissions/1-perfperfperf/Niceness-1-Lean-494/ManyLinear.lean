import ManyDirections
import AuxIteration

/-!
# Joining the structured and linear stages

The auxiliary laws for structured elimination are sampled from fixed
uniform seeds. The linear stages can use arbitrary laws.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {U : Type} [Fintype U] [Nonempty U] {R : ℕ} {h : U → ℤ}

def Samples (p : LawAE) (h : U → ℤ) : Prop :=
  ∀ g : ShiftAE → ℝ, p.avg g = 𝔼 u, 𝔼 v, g (h u,h v)

theorem shifted_bounds (h : U → ℤ) (k : ℕ) (hr : 0 < R)
    {f : ℤ → ℂ} (hf : unitAE f) :
    0 ≤ shifted R h k (fun _ => f) ∧ shifted R h k (fun _ => f) ≤ 1 := by
  induction k generalizing f with
  | zero =>
    let inst : NeZero R := ⟨hr.ne'⟩
    rw [shifted]
    exact ⟨norm_nonneg _,(RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le univ_nonempty fun _ _ => hf _)⟩
  | succ k ih =>
    rw [shifted]
    exact ⟨expect_nonneg fun u _ => expect_nonneg fun v _ =>
        (ih (hf.pair (h u,h v))).1,
      expect_le univ_nonempty fun u _ => expect_le univ_nonempty fun v _ =>
        (ih (hf.pair (h u,h v))).2⟩

theorem shifted_linear {p : LawAE} (hp : Samples p h) (k : ℕ)
    (hr : 0 < R) (l : List (StageAE R)) (hl : l ≠ [])
    {f : ℤ → ℂ} (hf : unitAE f) :
    shifted R h k (fun _ => fullAE f l) ^ (2^l.length) ≤
      cubeAE R (List.replicate k p ++ l.map StageAE.law) f + 2^k * budgetAE l := by
  induction k generalizing l f with
  | zero =>
    have hi := iterationAE hr l hl hf
    rw [←budget_eqAE] at hi
    rw [shifted,List.replicate_zero,List.nil_append,pow_zero,one_mul]
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,norm_div,Complex.norm_natCast]
    rw [magAE,←Fin.sum_univ_eq_sum_range] at hi
    exact hi
  | succ k ih =>
    let v := fun u w => shifted R h k (Row.deriv (fun _ => fullAE f l) (h u) (h w))
    rw [shifted,List.replicate_succ,List.cons_append,cubeAE,hp]
    apply (power_average l.length (fun u => 𝔼 w, v u w)).trans
    let loss := (2:ℝ)^(k+1) * budgetAE l
    let G := fun u w => cubeAE R (List.replicate k p ++ l.map StageAE.law)
      (pairAE (h u,h w) f)
    have point (u w : U) : v u w ^ (2^l.length) ≤ G u w + loss := by
      let d := (h u,h w)
      have hi := ih (liftsAE d l) (by simpa [liftsAE]) (hf.pair d)
      have lower : (2:ℝ)^k * budgetAE (liftsAE d l) ≤ loss := by
        rw [show loss = (2:ℝ)^k * (2*budgetAE l) by unfold loss; ring]
        exact mul_le_mul_of_nonneg_left (lift_budgetAE _ _) (by positivity)
      apply le_trans _ (add_le_add le_rfl lower)
      rw [lift_allAE] at hi
      simp only [liftsAE,List.length_map,List.map_map,Function.comp_def,StageAE.lift] at hi
      exact hi
    have moving (u : U) : (𝔼 w, v u w) ^ (2^l.length) ≤ (𝔼 w, G u w)+loss := by
      apply (power_average _ _).trans
      have hu := expect_le_expect (s := univ) fun w _ => point u w
      rw [expect_add_distrib,Fintype.expect_const] at hu
      exact hu
    have hu := expect_le_expect (s := univ) fun u _ => moving u
    rw [expect_add_distrib,Fintype.expect_const] at hu
    exact hu

end Niceness.Audit.Many
