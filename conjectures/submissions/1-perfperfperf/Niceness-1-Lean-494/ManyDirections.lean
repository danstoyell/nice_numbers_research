import ManyElim

/-!
# A single average of ordinary differences

The endpoint error is explicit at every depth. There is no test on any
of the sampled shifts. The number of directions is the same for every
choice of the masks and all auxiliary terms.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row FloorRow
open scoped BigOperators

variable {U : Type} [Fintype U] [Nonempty U] {R M : ℕ} {h : U → ℤ}
    {S : Set ℤ} {F : Unit → ℤ → ℂ}

theorem power_average (k : ℕ) (f : U → ℝ) :
    (𝔼 i, f i) ^ (2^k) ≤ 𝔼 i, f i ^ (2^k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h := expect_mul_sq_le_sq_mul_sq univ (fun _ : U => (1:ℝ)) f
    simp only [one_mul, one_pow, Fintype.expect_const] at h
    simp only [pow_succ' 2 k,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih fun i => (f i)^2)

theorem power_error {x e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2)
    (he : 0 ≤ e) (he' : e ≤ 1) (n : ℕ) :
    (x+e)^n ≤ x^n + 4^n*e := by
  induction n with
  | zero => simp [he]
  | succ n ih =>
    have h₀ : x^n ≤ 4^n := pow_le_pow_left₀ hx (by linarith) n
    rw [pow_succ,pow_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ x+e)).trans
    nlinarith [mul_le_mul_of_nonneg_right h₀ he,
      mul_le_mul_of_nonneg_left (show x+e ≤ 3 by linarith) (by positivity : 0 ≤ 4^n*e)]

def shifted (R : ℕ) (h : U → ℤ) : ℕ → (Unit → ℤ → ℂ) → ℝ
  | 0,F => ‖𝔼 z : Fin R, F () z.val‖
  | k+1,F => 𝔼 u, 𝔼 v, shifted R h k (deriv F (h u) (h v))

def endpoint : ℕ → ℝ
  | 0 => 0
  | k+1 => endpoint k + 4 ^ (2^k)

omit [Nonempty U] in
theorem envelope_nonneg (R M : ℕ) (h : U → ℤ) (k : ℕ) (F : Unit → ℤ → ℂ) :
    0 ≤ envelope R M h k F := by
  cases k <;> rw [envelope] <;> positivity

theorem envelope_le_two (hR : 0 < R) (he : 4*(M:ℝ)/R ≤ 1)
    (h : U → ℤ) (k : ℕ) (hF : Mask F S) :
    envelope R M h k F ≤ 2 := by
  induction k generalizing F S with
  | zero =>
    let inst : NeZero R := ⟨ne_of_gt hR⟩
    rw [envelope]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply expect_le univ_nonempty
    intro a _
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply expect_le univ_nonempty
    exact fun z _ => (hF.1 a z.val).trans (by norm_num)
  | succ k ih =>
    rw [envelope,Real.sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    have H : (𝔼 u, 𝔼 v, envelope R M h k (deriv F (h u) (h v))) ≤ 2 :=
      expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
        ih (hF.deriv_mask _ _)
    linarith

end Niceness.Audit.Many
