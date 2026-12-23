import WindowRate
import StripCost

/-! # Uniform rate selection for the interior strip induction -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real Many Progression
open WindowRate (maximize cost rate extra epsilon)
open scoped Classical

structure Rates (k m : ℕ) (B C A D : ℝ) : Prop where
  grow : B+20 ≤ A
  dp : 0<D
  upper : ∀ b : ℕ, 1 ≤ b → exp (-A*b) ≤ 1/256
  endp : ∀ b : ℕ, 1 ≤ b → endpoint k * (4*exp (-A*b)) ≤ 1
  outer : ∀ b : ℕ, 1 ≤ b →
    ((m:ℝ)+1)*(4096*exp (-A*b)) ≤ exp (-(B+20)*b)
  small : ∀ b : ℕ, 1 ≤ b → ∀ d ≤ m,
    (C^b)^(2^(k+d))*(Strip.loss k d*exp (-A*b)) ≤ exp (-(B+20)*b) ^ (2^(k+d))
  eps : ∀ b : ℕ, 1 ≤ b → ∀ d ≤ m,
    exp (-D*b) ≤ exp (-A*b)*(exp (-A*b)/64)^(k+d)

theorem rates (k m : ℕ) {B C : ℝ} (hb : 0<B) (hc : 1 ≤ C) : ∃ A D, Rates k m B C A D := by
  let w := B+20+|((m:ℝ)+1)*4096|
  let q := max (max (B+20) 256) (max |endpoint k*4| w)
  obtain ⟨A,hq,hA⟩ := maximize m
    (fun d => rate (B+20) C (Strip.loss k d) (2^(k+d))) q
  obtain ⟨D,hp,hD⟩ := maximize m (fun d => extra A (k+d)) 1
  obtain ⟨hx,hy⟩ := max_le_iff.mp hq
  obtain ⟨hg,hu⟩ := max_le_iff.mp hx
  obtain ⟨he,ho⟩ := max_le_iff.mp hy
  refine ⟨A,D,hg,by linarith,?_,?_,?_,?_,?_⟩
  · intro b bp
    have e := UpperLayout.absorb (by exact_mod_cast bp : (1:ℝ) ≤ b)
      (A:=0) (D:=A) (c:=256) (by simpa using hu)
    rw [neg_zero,zero_mul,exp_zero] at e
    linarith only [e]
  · intro b bp
    have e := UpperLayout.absorb (by exact_mod_cast bp : (1:ℝ) ≤ b)
      (A:=0) (D:=A) (c:=endpoint k*4) (by simpa using he)
    rw [neg_zero,zero_mul,exp_zero,mul_assoc] at e
    exact e
  · intro b bp
    rw [←mul_assoc]
    exact UpperLayout.absorb (by exact_mod_cast bp : (1:ℝ) ≤ b) ho
  · intro b bp d hd
    have hpow : WindowRate.target (B+20) b ≤ exp (-(B+20)*b) := by
      have e : exp (-(B+20)*b) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      unfold WindowRate.target
      exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 6)).trans
        (pow_le_of_le_one (exp_pos _).le e (by decide))
    apply le_trans _ ((WindowRate.cost bp (le_refl b) hc (Strip.loss_pos _ _).le (hA d hd)).trans
      (pow_le_pow_left₀ (by unfold WindowRate.target; positivity) hpow _))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hc) _)
        (pow_le_pow_right₀ hc (by omega : b ≤ 4*b)) _)
      (mul_nonneg (Strip.loss_pos _ _).le (exp_pos _).le)
  · intro b bp d hd
    exact epsilon bp (hD d hd)

end Niceness.Audit.StripLayout
