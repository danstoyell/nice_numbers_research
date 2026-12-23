import CarryParseval

/-!
# Quantitative near-extremizers with a controlled unit step
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℂ} {ε : ℝ}

theorem almost_const (hf : UnitMask f) {L : ℂ}
    (hc : 𝔼 x, ‖f x - L‖ ≤ ε) : Flat 1 (2*ε) f := by
  intro h
  change 𝔼 x, ‖1-diff h f x‖ ≤ _
  simp_rw [diff_norm hf]
  have he : 𝔼 x, ‖f (x+h) - L‖ = 𝔼 x, ‖f x - L‖ :=
    Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  refine (expect_le_expect (s := univ) fun x _ =>
    norm_sub_le_norm_sub_add_norm_sub (f (x+h)) L (f x)).trans ?_
  rw [expect_add_distrib, he]
  simp_rw [norm_sub_rev L]
  linarith

theorem cost_formula (s : ℕ) (f : G → ℂ) :
    cost s f = 𝔼 x, 𝔼 h : Fin s → G, ‖1 - ∏ ω : Finset (Fin s), Dual.vertex f x h ω‖ := by
  induction s generalizing f with
  | zero =>
    have hu : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
    simp only [cost, hu, prod_singleton, Dual.vertex_empty, Fintype.expect_const]
  | succ s ih =>
    rw [cost]
    simp_rw [ih]
    rw [expect_comm]
    apply expect_congr rfl
    intro x _
    let e := Fin.consEquiv (fun _ : Fin (s+1) => G)
    rw [← Fintype.expect_equiv e (fun u =>
      ‖1-∏ ω : Finset (Fin (s+1)), Dual.vertex f x (e u) ω‖)
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    apply expect_congr rfl
    intro h _
    apply expect_congr rfl
    intro k _
    change _ = ‖1 - ∏ ω : Finset (Fin (s+1)), Dual.vertex f x (Fin.cons h k) ω‖
    rw [Dual.split_cube, map_prod, ← prod_mul_distrib]
    congr 2
    apply prod_congr rfl
    intro ω _
    unfold Dual.vertex
    split <;> simp [diff, add_right_comm x _ h]

variable {b : ℕ} [NeZero b] {g : Fin b → ℂ}

theorem two_max (hg : UnitMask g) (h : Flat 2 ε g) (he : ε ≤ 1/4) :
    ∃ k, 1 - 2*ε ≤ ‖fourier g k‖ := by
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun j => ‖fourier g j‖) univ_nonempty
  have hsum : ∑ j, ‖fourier g j‖^2 = 1 := by rw [parseval]; simp [hg _]
  have hmax : ∑ j, ‖fourier g j‖^4 ≤ ‖fourier g k‖ := by
    have hbound : ‖fourier g k‖ ≤ 1 := by
      apply (Circle.norm_average _).trans
      apply expect_le univ_nonempty
      intro i _
      rw [norm_mul, tone_norm, hg, one_mul]
    calc
      _ ≤ ∑ j, ‖fourier g j‖^2 * ‖fourier g k‖ := by
        apply sum_le_sum
        intro j hj
        rw [show 4 = 2+2 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (hk _ hj) _).trans
            (pow_le_of_le_one (norm_nonneg _) hbound (by decide))) (sq_nonneg _)
      _ = _ := by rw [← sum_mul, hsum, one_mul]
  rw [fourth] at hmax
  refine ⟨k, le_trans (le_expect univ_nonempty ?_) hmax⟩
  intro u _
  have heq : ac g u = conj (𝔼 x, diff u g x) := by
    rw [conj_mean]
    exact expect_congr rfl (fun i _ => by simp [diff, mul_comm])
  rw [heq, RCLike.norm_conj]
  have hm := mean_lower (diff_unit hg u) (h u)
  nlinarith [sq_nonneg ε]

theorem inverse (n : ℕ) (hg : UnitMask g)
    (hc : 2^(n+2) * cost (n+2) g ≤ ε)
    (hε : 2^n * ε ≤ 1/4) {L : ℂ}
    (hgen : 𝔼 x, ‖diff 1 g x - L‖ ≤ ε/2) :
    ∃ k, 1 - 2*(2^n * ε) ≤ ‖fourier g k‖ := by
  apply two_max hg _ hε
  apply to_two n hg (flat_mono _ hc (flat_of_cost _ hg)) hε
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    almost_const (diff_unit hg _) hgen

end Niceness.Audit.Carry
