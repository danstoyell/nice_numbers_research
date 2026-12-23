import CarryMixed

/-!
# A single untouched vertex controls a mixed cube
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

theorem reflect_set (I : Face s) (f : Face s → G → ℂ) (hf : ∀ A, Contour.Bounded (f A)) :
    ‖mixed f‖^(2^I.card) ≤ ‖mixed (fun A => f (A ∪ I))‖ := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) (reflect_le i f hf) _).trans
    have h := ih (reflect i f) (fun A => hf _)
    simpa only [reflect,union_insert] using h

theorem real_cube (hs : 0 < s) (f : G → ℂ) :
    ‖Dual.cubeMean s f‖ = Dual.cubePower s f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have he : Dual.cubeMean (n+1) f = ((Dual.cubePower (n+1) f : ℝ) : ℂ) := by
    rw [Dual.cubePower, Dual.cubeMean_succ, Complex.re_expect]
    simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_re, Complex.ofReal_sum,
      Complex.ofReal_div, Complex.ofReal_natCast]
  rw [he, Complex.norm_of_nonneg (Dual.cubePower_nonneg (by omega) _)]

theorem mixed_le (hs : 0 < s) (f : Face s → G → ℂ) (hf : ∀ A, Contour.Bounded (f A)) :
    ‖mixed f‖ ≤ Dual.gowersNorm s (f univ) := by
  have h := reflect_set univ f hf
  apply le_of_pow_le_pow_left₀ (by positivity : 2^s ≠ (0:ℕ))
    (show 0 ≤ Dual.gowersNorm s (f univ) from Real.rpow_nonneg (Dual.cubePower_nonneg hs _) _)
  rw [Dual.gowersNorm_pow hs,← real_cube hs]
  have hu (A : Face s) : A ∪ univ = univ := by ext; simp
  simp only [hu,card_univ,Fintype.card_fin] at h
  exact h

theorem norm_shift (s : ℕ) (f : G → ℂ) (y : G) :
    Dual.gowersNorm s (shift y f) = Dual.gowersNorm s f := by
  have he : Dual.cubeMean s (shift y f) = Dual.cubeMean s f := by
    apply Fintype.expect_equiv (Equiv.addRight y)
    intro x
    simp only [Dual.vertex, Equiv.coe_addRight, shift,add_right_comm x _ y]
  simp only [Dual.gowersNorm,Dual.cubePower,he]

variable {b : ℕ} [NeZero b]

open Fin.NatCast in
theorem mixed_draw (hs : 0 < s) (f : Face s → Fin b → ℂ)
    (hf : ∀ A, Contour.Bounded (f A)) (c : State s) :
    ‖𝔼 w : Draw s b, ∏ A : Face s, signed A (f A (digit w c A))‖ ≤
      Dual.gowersNorm s (f univ) := by
  let g := fun A => shift (c A : Fin b) (f A)
  have hg : ∀ A, Contour.Bounded (g A) := fun A _ => hf A _
  have h := mixed_le hs g hg
  unfold g at h
  rw [norm_shift] at h
  rw [← univ_product_univ, expect_product]
  simp only [digit_eq]
  exact h

end Niceness.Audit.Carry
