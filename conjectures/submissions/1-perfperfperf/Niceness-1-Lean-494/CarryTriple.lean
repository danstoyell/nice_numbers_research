import CarryMean

/-! # Three digits with nearly maximal operator norm -/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {s b : ℕ} [NeZero b] {a f g : Fin b → ℂ} {v : State s → ℂ} {c : State s}
  {τ ε : ℝ}

theorem triple_unit (hs : 2 ≤ s) (hb : width s ≤ b) (ha : Contour.Bounded a)
    (hf : UnitMask f) (hg : UnitMask g) (hv : Cap v) (hc : legal c)
    (hτ : 0 < τ) (hbτ : 2/(b:ℝ) ≤ τ) (he : 0 ≤ ε)
    (heτ : loss s * (loss s * ε) ≤ τ^2/2)
    (h : 1 - ‖op a (op f (op g v)) c‖ ≤ ε) :
    ∃ β : ℝ, 1 - ‖Dual.cubeMean s (twist β f)‖ ≤ τ^2/2 + mass s * (4*τ) ∧
      ∃ L : ℂ, 𝔼 x, ‖diff 1 (twist β f) x - L‖ ≤ 4*τ := by
  have hfb : Contour.Bounded f := fun i => (hf i).le
  have hgb : Contour.Bounded g := fun i => (hg i).le
  have hs' : 0 < s := by omega
  have hL := loss_large s
  have hl : 0 ≤ loss s * ε := mul_nonneg (by linarith) he
  have heτ' : loss s * ε ≤ τ^2/2 := (le_mul_of_one_le_left hl hL).trans heτ
  obtain ⟨hf0,hf1⟩ := high_children ha (op_cap hfb (op_cap hgb hv)) hc hs' hb he h
  obtain ⟨hg0,hg1⟩ := high_children hfb (op_cap hgb hv) legal_zero hs' hb hl hf0
  obtain ⟨η,hη,hη'⟩ := step_of_large hf (op_cap hgb hv) hs'
    (strong_of_large hf (op_cap hgb hv) legal_zero hτ.le (hf0.trans heτ'))
    (strong_of_large hf (op_cap hgb hv) (legal_spike hs') hτ.le (hf1.trans heτ'))
  obtain ⟨μ,hμ,hμ'⟩ := step_of_large hg hv hs'
    (strong_of_large hg hv legal_zero hτ.le (hg0.trans heτ))
    (strong_of_large hg hv (legal_spike hs') hτ.le (hg1.trans heτ))
  obtain ⟨β,hβ⟩ := phase_root (b := b) hμ
  refine ⟨β,?_,_,(twist_step hf hη hη' β).trans (by linarith)⟩
  refine (response_mean hs hf hg hv hμ hμ' (by positivity) hβ).trans ?_
  exact add_le_add (hf0.trans heτ') (mul_le_mul_of_nonneg_left
    (by linarith) (by unfold mass; positivity))

theorem triple (hs : 2 ≤ s) (hb : width s ≤ b) (ha : Contour.Bounded a)
    (hf : Contour.Bounded f) (hg : Contour.Bounded g) (hv : Cap v) (hc : legal c)
    (hτ : 0 < τ) (hbτ : 2/(b:ℝ) ≤ τ) (he : 0 ≤ ε)
    (heτ : loss s * (loss s * (4*ε)) ≤ τ^2/2)
    (h : 1 - ‖op a (op f (op g v)) c‖ ≤ ε) :
    (𝔼 i, ‖f i - ph (f i)‖) ≤ τ^2/2 ∧
    ∃ β : ℝ, 1 - ‖Dual.cubeMean s (twist β (ph ∘ f))‖ ≤ τ^2/2 + mass s * (4*τ) ∧
      ∃ L : ℂ, 𝔼 x, ‖diff 1 (twist β (ph ∘ f)) x - L‖ ≤ 4*τ := by
  have hfu : UnitMask (ph ∘ f) := fun i => ph_unit _
  have hgu : UnitMask (ph ∘ g) := fun i => ph_unit _
  constructor
  · have h0 := (high_children ha (op_cap hf (op_cap hg hv)) hc (by omega) hb he h).1
    apply (digit_close hf (op_cap hg hv) legal_zero).trans
    have hL := loss_large s
    have hn := mul_nonneg (show 0 ≤ loss s by linarith) he
    linarith [le_mul_of_one_le_left hn hL]
  · apply triple_unit hs hb ha hfu hgu hv hc hτ hbτ (by positivity) heτ
    have hu := improve_bound (improve_lift ha (improve_ph hf (op_cap hg hv))) hc
    have hw := improve_bound
      (improve_lift ha (improve_lift (f := ph ∘ f) (fun i => (hfu i).le) (improve_ph hg hv))) hc
    linarith

theorem far_max {ζ : ℝ} (hf : Contour.Bounded f) (hfar : Circle.Far f ζ)
    (hph : 𝔼 i, ‖f i - ph (f i)‖ ≤ ε) (β : ℝ) (k : Fin b) :
    ‖fourier (twist β (ph ∘ f)) k‖ ≤ 1-ζ^2/2 + ε := by
  let x := -(β + k.val / (b:ℝ))
  let u := fun i : Fin b => Joint.wave (-(x*i.val))
  let z := 𝔼 i, f i * u i
  have hz : ‖z‖ ≤ 1-ζ^2/2 := by
    unfold z u
    rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, Fintype.card_fin,
      div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos b))]
    exact Circle.far_fourier hf hfar x
  have he : fourier (twist β (ph ∘ f)) k = 𝔼 i, ph (f i) * u i := by
    apply expect_congr rfl
    intro i _
    unfold twist u x
    rw [Function.comp_apply, tone_formula, mul_assoc, ← Joint.wave_add, neg_mul, neg_neg, add_mul]
  rw [he]
  have hd : ‖z - 𝔼 i, ph (f i)*u i‖ ≤ ε := by
    unfold z
    rw [← expect_sub_distrib]
    refine (Circle.norm_average _).trans ?_
    simp only [← sub_mul, norm_mul, u, Joint.wave_norm, mul_one]
    exact hph
  linarith [norm_sub_norm_le (𝔼 i, ph (f i) * u i) z, norm_sub_rev z (𝔼 i, ph (f i) * u i)]

end Niceness.Audit.Carry
