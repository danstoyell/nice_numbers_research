import CarryChildren

/-! # Normalizing digit masks while preserving near equality -/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

def ph (z : ℂ) := Complex.exp ((z.arg : ℂ)*Complex.I)

theorem ph_unit (z : ℂ) : ‖ph z‖ = 1 := by simp [ph, Complex.norm_exp]

theorem ph_mul (z : ℂ) : (‖z‖:ℂ) * ph z = z := Complex.norm_mul_exp_arg_mul_I _

theorem ph_dist {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z - ph z‖ = 1 - ‖z‖ := by
  calc
    _ = ‖((‖z‖:ℂ)-1)*ph z‖ := by rw [sub_mul, ph_mul, one_mul]
    _ = _ := by
      rw [norm_mul, ph_unit, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring

theorem concentrated {X : Type} [Fintype X] [Nonempty X] {F : X → ℂ}
    (hf : ∀ x, ‖F x‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : 1 - ‖𝔼 x, F x‖ ≤ δ^2/2) :
    ∃ L : ℂ, ‖L‖ = 1 ∧ 𝔼 x, ‖F x - L‖ ≤ δ := by
  let z := 𝔼 x, F x
  let L := ph z
  have hL : ‖L‖ = 1 := ph_unit _
  have hz : 𝔼 x, (F x * conj L).re = ‖z‖ := by
    rw [← Complex.re_expect, ← expect_mul]
    change (z*conj L).re = ‖z‖
    have hl : (‖z‖:ℂ)*L = z := ph_mul z
    conv_lhs => rw [← hl, mul_assoc, cancel hL, mul_one, Complex.ofReal_re]
  have hs (x) : ‖F x-L‖^2 ≤ 2 - 2*(F x * conj L).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hL]
    nlinarith [hf x, norm_nonneg (F x)]
  have he := (Circle.mean_sq (fun x => ‖F x-L‖)).trans (expect_le_expect (fun x _ => hs x))
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect, hz] at he
  change 1 - ‖z‖ ≤ _ at h
  exact ⟨L,hL,le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hδ (by linarith)⟩

variable {b s : ℕ} [NeZero b] {f : Fin b → ℂ} {c : State s} {v v' : State s → ℂ}

theorem one_ph (f : Fin b → ℂ) (c : State s) (w : Draw s b) :
    (‖one f c w‖:ℂ) * one (ph ∘ f) c w = one f c w := by
  simp only [one, norm_prod, Complex.ofReal_prod, ← prod_mul_distrib, Function.comp_apply]
  apply prod_congr rfl
  intro A _
  have hr (r : ℝ) : signed A (r:ℂ) = r := by unfold signed; split <;> simp
  rw [signed_norm, ← hr, ← signed_mul, ph_mul]

def Improvement (v v' : State s → ℂ) :=
  ∀ c, legal c → ‖v c - v' c‖ ≤ 1 - ‖v c‖

theorem average_improvement {X : Type} [Fintype X] [Nonempty X] {F G : X → ℂ}
    (h : ∀ x, ‖F x-G x‖ ≤ 1-‖F x‖) : ‖(𝔼 x, F x) - 𝔼 x, G x‖ ≤ 1 - ‖𝔼 x, F x‖ := by
  rw [← expect_sub_distrib]
  refine (Circle.norm_average _).trans ((expect_le_expect (fun x _ => h x)).trans ?_)
  rw [expect_sub_distrib, Fintype.expect_const]
  exact sub_le_sub_left (Circle.norm_average _) _

theorem improve_ph (hf : Contour.Bounded f) (hv : Cap v) :
    Improvement (op f v) (op (ph ∘ f) v) := by
  intro c hc
  apply average_improvement
  intro w
  have hu : UnitMask (ph ∘ f) := fun _ => ph_unit _
  have hn := one_le hf c w
  have hd : ‖one f c w - one (ph ∘ f) c w‖ = 1-‖one f c w‖ := by
    calc
      _ = ‖((‖one f c w‖:ℂ)-1) * one (ph ∘ f) c w‖ := by rw [sub_mul, one_ph, one_mul]
      _ = _ := by
        rw [norm_mul, one_norm hu, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
  rw [← sub_mul, norm_mul, hd, norm_mul]
  linarith [hv _ (next_legal (NeZero.pos b) w hc)]

theorem improve_lift (hf : Contour.Bounded f) (h : Improvement v v') :
    Improvement (op f v) (op f v') := by
  intro c hc
  apply average_improvement
  intro w
  rw [← mul_sub, norm_mul, norm_mul]
  have hx := h _ (next_legal (NeZero.pos b) w hc)
  linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (one f c w)), one_le hf c w]

theorem improve_bound (h : Improvement v v') (hc : legal c) :
    1 - ‖v' c‖ ≤ 2 * (1 - ‖v c‖) := by
  linarith [h c hc, norm_sub_norm_le (v c) (v' c)]

theorem digit_close (hf : Contour.Bounded f) (hv : Cap v) (hc : legal c) :
    𝔼 x, ‖f x - ph (f x)‖ ≤ 1 - ‖op f v c‖ := by
  simp_rw [ph_dist (hf _)]
  rw [expect_sub_distrib, Fintype.expect_const]
  apply sub_le_sub_left
  apply (Circle.norm_average _).trans
  rw [← digit_uniform c ∅ (fun x => ‖f x‖)]
  apply expect_le_expect
  intro w _
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hv _ (next_legal (NeZero.pos b) w hc))).trans
  rw [one, norm_prod, ← mul_prod_erase _ _ (mem_univ ∅), signed_norm]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun A _ => by rw [signed_norm]; exact hf _

end Niceness.Audit.Carry
