import ManyCombined
import AuxShiftLaws

/-!
# Charging unshifted boundary counts after structured elimination
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row FloorRow AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {U X : Type} [Fintype U] [Nonempty U] [Fintype X] {R M r b : ℕ} [NeZero b]
    {h : U → ℤ} {P : X → Polynomial ℝ} {S : Set ℤ}
    {f : ℤ → ℂ} {A : ℤ → ℂ} {C B : ℝ} {w : X → Fin b → ℂ}

theorem shifted_local {p : LawAE} (hp : Samples p h) (k : ℕ)
    (hr : 0 < R) {M : ℕ} (hh : ∀ u, |h u| ≤ (M:ℤ)) (l : List (StageAE R)) (hl : l ≠ [])
    {f : ℤ → ℂ} (hf : unitAE f) :
    shifted R h k (fun _ => fullAE f l) ^ (2^l.length) ≤
      cubeAE R (List.replicate k p ++ l.map StageAE.law) f + 2^k * billAF l (k*M) := by
  induction k generalizing l f with
  | zero =>
    have hi := iterationAF hr l hl hf
    simp only [zero_mul] at *
    rw [shifted,List.replicate_zero,List.nil_append,pow_zero,one_mul]
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,norm_div,Complex.norm_natCast]
    rw [magAE,←Fin.sum_univ_eq_sum_range] at hi
    exact hi
  | succ k ih =>
    let v := fun u w => shifted R h k (Row.deriv (fun _ => fullAE f l) (h u) (h w))
    rw [shifted,List.replicate_succ,List.cons_append,cubeAE,hp]
    apply (power_average l.length (fun u => 𝔼 w, v u w)).trans
    let loss := (2:ℝ)^(k+1) * billAF l ((k+1)*M)
    let G := fun u w => cubeAE R (List.replicate k p ++ l.map StageAE.law)
      (pairAE (h u,h w) f)
    have point (u w : U) : v u w ^ (2^l.length) ≤ G u w + loss := by
      let d := (h u,h w)
      have hi := ih (liftsAE d l) (by simpa [liftsAE]) (hf.pair d)
      have lower : (2:ℝ)^k * billAF (liftsAE d l) (k*M) ≤ loss := by
        rw [show loss = (2:ℝ)^k * (2*billAF l (k*M+M)) by unfold loss; rw [Nat.succ_mul]; ring]
        exact mul_le_mul_of_nonneg_left (lift_billAF l d (H:=M) (by change (h u).natAbs ≤ M;have := abs_le.mp (hh u);omega) (by change (h w).natAbs ≤ M;have := abs_le.mp (hh w);omega) (k*M)) (by positivity)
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

theorem mixed_local {p : LawAE} (hs : Samples p h) (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hM : 4*(M:ℝ)/R ≤ 1) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : unitAE f) (ha : Scalar B A) (ha' : Mask (fun _ => A : Unit → ℤ → ℂ) S)
    (hB : 1 ≤ B) (hc : 0 ≤ C) (hw' : ∀ i, Cost r C (w i))
    (l : List (StageAE R)) (hl : l ≠ [])
    (he : endpoint (4 + Depth.totalDirections r) * (4*M/R) ≤ 1) :
    let k := 4 + Depth.totalDirections r
    let n := k + l.length
    ‖𝔼 z : Fin R, (∏ i, w i (readDigit b (P i) z.val)) *
        (A z.val * fullAE f l z.val)‖ ^ (2^n) ≤
      (C ^ Fintype.card X * B)^(2^n) *
        (cubeAE R (List.replicate k p ++ l.map StageAE.law) f +
          2^k * billAF l (k*M) + 4^(2^l.length) * (endpoint k * (4*M/R))) := by
  intro k n
  have bound := structured_scalar hp hw hR hM hh (full_capAE l hf) ha ha' hB hc hw'
  obtain ⟨h₀,h₁⟩ := shifted_bounds h k hR (full_capAE l hf)
  have hE : 0 ≤ endpoint k * (4*M/R) :=
    mul_nonneg (endpoint_nonneg k) (by positivity)
  have hB₀ := zero_le_one.trans hB
  rw [show 2^n = 2^k * 2^l.length from pow_add _ _ _,pow_mul,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) bound _).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (power_error h₀ (h₁.trans (by norm_num)) hE he _).trans
    (add_le_add_left (shifted_local hs k hR hh l hl hf) _)

end Niceness.Audit.Many
