import ManyDirections

/-! # The finite test for a bounded structured product -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row FloorRow
open scoped BigOperators

variable {U : Type} [Fintype U] [Nonempty U] {R M : ℕ} {h : U → ℤ}
    {S : Set ℤ} {F : Unit → ℤ → ℂ}

theorem envelope_power (hR : 0 < R) (he : 4*(M:ℝ)/R ≤ 1)
    (h : U → ℤ) (k : ℕ) (hF : Mask F S) :
    (envelope R M h k F)^(2^k) ≤ shifted R h k F + endpoint k * (4*M/R) := by
  induction k generalizing F S with
  | zero => simp [envelope,shifted,endpoint]
  | succ k ih =>
    let E := fun u v => envelope R M h k (deriv F (h u) (h v))
    let e := 4*(M:ℝ)/R
    have he0 : 0 ≤ e := by unfold e; positivity
    have h0 : 0 ≤ 𝔼 u, 𝔼 v, E u v :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => envelope_nonneg _ _ _ _ _
    have h1 : (𝔼 u, 𝔼 v, E u v) ≤ 2 :=
      expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
        envelope_le_two hR he h k (hF.deriv_mask _ _)
    rw [envelope, pow_succ' 2 k,pow_mul,Real.sq_sqrt (add_nonneg h0 he0)]
    apply (power_error h0 h1 he0 he _).trans
    rw [shifted,endpoint,add_mul,←add_assoc]
    apply add_le_add_left
    apply (power_average k (fun u => 𝔼 v, E u v)).trans
    have upper (u : U) :
        (𝔼 v, E u v)^(2^k) ≤
          (𝔼 v, shifted R h k (deriv F (h u) (h v))) + endpoint k * e := by
      apply (power_average k (E u)).trans
      have hsum := expect_le_expect (s := univ) (fun v _ => ih (hF.deriv_mask (h u) (h v)))
      rw [expect_add_distrib,Fintype.expect_const] at hsum
      exact hsum
    have hsum := expect_le_expect (s := univ) (fun u _ => upper u)
    rw [expect_add_distrib,Fintype.expect_const] at hsum
    exact hsum

theorem structured_test {X : Type} [Fintype X] {r b : ℕ} [NeZero b] {P : X → Polynomial ℝ}
    (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hM : 4*(M:ℝ)/R ≤ 1) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : Mask F S) {f : X → Fin b → ℂ} {C : ℝ}
    (hc : 0 ≤ C) (hw' : ∀ i, Cost r C (f i)) :
    let D := Depth.totalDirections r
    ‖𝔼 z : Fin R, (∏ i, f i (readDigit b (P i) z.val)) * F () z.val‖ ^ (2^D) ≤
      (C ^ Fintype.card X)^(2^D) * (shifted R h D F + endpoint D * (4*M/R)) := by
  intro D
  apply (pow_le_pow_left₀ (norm_nonneg _) (eliminate_fin hp hw hR hh hf hc hw') _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (envelope_power hR hM h D hf) (by positivity)

end Niceness.Audit.Many
