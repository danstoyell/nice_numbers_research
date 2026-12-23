import CarryDegree

/-! # A Fourier coefficient near one from second derivative control -/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {b : ℕ} [NeZero b]

def root (b : ℕ) := Complex.exp (2*Real.pi*Complex.I/b)
def tone (k x : Fin b) := (root b ^ x.val)^k.val

theorem primitive : IsPrimitiveRoot (root b) b := Complex.isPrimitiveRoot_exp _ (NeZero.ne b)

omit [NeZero b] in
theorem tone_formula (k x : Fin b) :
    tone k x = Joint.wave (k.val / (b:ℝ) * x.val) := by
  unfold tone root Joint.wave
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

omit [NeZero b] in
theorem tone_norm (k x : Fin b) : ‖tone k x‖ = 1 := by rw [tone_formula, Joint.wave_norm]

theorem tone_add (k x y : Fin b) : tone k (x+y) = tone k x * tone k y := by
  have h : root b ^ ((x.val+y.val)%b) = root b ^ (x.val+y.val) := by
    conv_rhs => rw [← Nat.mod_add_div (x.val+y.val) b]
    rw [pow_add, pow_mul, primitive.pow_eq_one, one_pow, mul_one]
  rw [tone, tone, tone, Fin.val_add, h, pow_add, mul_pow]

theorem sum_tone (x : Fin b) : ∑ k, tone k x = if x = 0 then (b:ℂ) else 0 := by
  unfold tone
  rw [Fin.sum_univ_eq_sum_range (fun n => (root b ^ x.val)^n)]
  split
  · subst x
    simp
  · rename_i hx
    have hne : root b ^ x.val ≠ 1 := by
      intro he
      apply hx
      apply Fin.ext
      exact primitive.pow_inj x.isLt (NeZero.pos b) (by simpa using he)
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow, sub_self]

def fourier (f : Fin b → ℂ) (k : Fin b) := 𝔼 x, f x * tone k x
def ac (f : Fin b → ℂ) (h : Fin b) := 𝔼 x, f (x+h) * conj (f x)

theorem conj_mean {X : Type} [Fintype X] (g : X → ℂ) :
    conj (𝔼 x, g x) = 𝔼 x, conj (g x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

theorem fourier_sq (f : Fin b → ℂ) (k : Fin b) :
    ((‖fourier f k‖^2:ℝ):ℂ) = fourier (ac f) k := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, fourier, conj_mean,
    Fintype.expect_mul_expect, expect_comm, fourier]
  simp only [ac, expect_mul]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro y _
  symm
  apply Fintype.expect_equiv (Equiv.addLeft y)
  intro h
  rw [Equiv.coe_addLeft, tone_add, map_mul,
    show f (y+h) * (tone k y * tone k h) * (conj (f y)*conj (tone k y)) =
      f (y+h)*conj (f y)*tone k h * (tone k y * conj (tone k y)) by ring,
    cancel (tone_norm _ _), mul_one]

theorem parseval (f : Fin b → ℂ) : ∑ k, ‖fourier f k‖^2 = 𝔼 x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [fourier_sq, fourier, ← expect_sum_comm, ← mul_sum, sum_tone]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, Fintype.card_fin,
    mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne b : (b:ℂ) ≠ 0)]
  simp only [ac, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem fourth (f : Fin b → ℂ) : ∑ k, ‖fourier f k‖^4 = 𝔼 h, ‖ac f h‖^2 := by
  rw [← parseval]
  apply sum_congr rfl
  intro k _
  rw [← fourier_sq, Complex.norm_of_nonneg (sq_nonneg _)]
  ring

end Niceness.Audit.Carry
