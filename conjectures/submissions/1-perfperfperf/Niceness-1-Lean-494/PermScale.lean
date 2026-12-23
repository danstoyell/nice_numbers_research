import PermMass

/-!
# Explicit numerical margin for the dense contribution

Set u = κ / 40000. A single term of the exponential series at u*b
pays for the factorial ratio. The second exponential below bounds u^(-2l).
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Real

theorem factorial_scale {u : ℝ} (hu : 0 < u) (b n : ℕ)
    (hn : (n:ℝ) ≤ u^2 * b) :
    (b:ℝ)^n ≤ exp (2 * u * b) * n.factorial := by
  have h1 : (u*b)^n ≤ exp (u*b) * n.factorial :=
    (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
      (pow_div_factorial_le_exp (u*b) (by positivity) n)
  have h2 : (u⁻¹)^n ≤ exp (u*b) := by
    have h : u⁻¹ ≤ exp (u⁻¹) := by linarith [add_one_le_exp u⁻¹]
    apply (pow_le_pow_left₀ (by positivity) h n).trans
    rw [← exp_nat_mul, exp_le_exp, ← div_eq_mul_inv, div_le_iff₀ hu]
    linarith
  calc
    _ = (u*b)^n * (u⁻¹)^n := by
      rw [← mul_pow, mul_right_comm, mul_inv_cancel₀ hu.ne', one_mul]
    _ ≤ (exp (u*b) * n.factorial) * exp (u*b) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by
      rw [mul_right_comm, ← exp_add, show u*b+u*b=2*u*b by ring]

theorem dense_scale_explicit {κ : ℝ} (hκ : 0 < κ) {b ℓ K : ℕ}
    (hb : 640000 ≤ κ*b) (hℓ : (ℓ:ℝ) ≤ (κ/40000)^2/2*b) (hK : κ*b ≤ K) :
    (9999/10000:ℝ)^K * 16 * (↑(b^ℓ:ℕ):ℝ)^2 ≤ ((2*ℓ).factorial:ℝ)/2 := by
  let u := κ/40000
  have hu : 0 < u := by unfold u; positivity
  have hn : ((2*ℓ:ℕ):ℝ) ≤ u^2 * b := by
    unfold u
    push_cast
    linarith
  have hb' : 32 ≤ exp (2*u*b) := by
    apply le_trans _ (add_one_le_exp _)
    unfold u
    linarith
  have hq : (9999/10000:ℝ)^K ≤ exp (-(4*u*b)) := by
    have h : (9999/10000:ℝ) ≤ exp (-1/10000) := by linarith [add_one_le_exp (-1/10000)]
    apply (pow_le_pow_left₀ (by norm_num) h K).trans
    rw [← exp_nat_mul, exp_le_exp]
    unfold u
    linarith
  rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm ℓ 2, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = (9999/10000:ℝ)^K * 32 * (b:ℝ)^(2*ℓ) := by ring
    _ ≤ exp (-(4*u*b)) * exp (2*u*b) * (exp (2*u*b) * (2*ℓ).factorial) :=
      mul_le_mul (mul_le_mul hq hb' (by norm_num) (by positivity))
        (factorial_scale hu b _ hn) (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← exp_add, ← exp_add, show -(4*u*b) + 2*u*b + 2*u*b = 0 by ring,
        exp_zero, one_mul]

theorem dense_scale (κ : ℝ) (hκ : 0 < κ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ N : ℕ, ∀ b ℓ K : ℕ, N ≤ b → (ℓ:ℝ) ≤ ξ*b → κ*b ≤ K →
      (9999/10000:ℝ)^K * 16 * (↑(b^ℓ:ℕ):ℝ)^2 ≤ ((2*ℓ).factorial:ℝ)/2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (640000/κ)
  refine ⟨(κ/40000)^2/2,by positivity,N,?_⟩
  intro b ℓ K hb hℓ hK
  apply dense_scale_explicit hκ _ hℓ hK
  rw [mul_comm, ← div_le_iff₀ hκ]
  exact hN.le.trans (by exact_mod_cast hb)

end Niceness.Audit.Joint.Perm
