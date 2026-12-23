import WindowRate

noncomputable section
namespace Niceness.Audit.WindowRate
open Finset Real Progression Many

structure Rates (k N : ℕ) (B C A D : ℝ) : Prop where
  grow : B+10 ≤ A
  dp : 0 < D
  upper : ∀ b : ℕ, 1 ≤ b → exp (-A*b) ≤ 1/128
  endp : ∀ b : ℕ, 1 ≤ b → endpoint k * (4*exp (-A*b)) ≤ 1
  outer : ∀ b : ℕ, 1 ≤ b →
    (9*(N:ℝ)+2)*exp (-A*b) ≤ target (B+10) b
  small : ∀ b : ℕ, 1 ≤ b → ∀ n ≤ N, ∀ m ≤ b,
    (C^(4*m))^(2^(k+n))*(factor k n*exp (-A*b)) ≤ target (B+10) b ^ (2^(k+n))
  eps : ∀ b : ℕ, 1 ≤ b → ∀ n ≤ N,
    exp (-D*b) ≤ exp (-A*b)*(exp (-A*b)/64)^(k+n)

theorem choose (k N : ℕ) {B C : ℝ} (hb : 0<B) (hc : 1 ≤ C) :
    ∃ A D, Rates k N B C A D := by
  let y := UpperLayout.price (B+10) (9*(N:ℝ)+2) 1
  let q := max (max (B+10) 128) (max |endpoint k*4| y)
  obtain ⟨A,hq,hA⟩ := maximize N
    (fun n => rate (B+10) C (factor k n) (2^(k+n))) q
  obtain ⟨D,hp,hD⟩ := maximize N (fun n => extra A (k+n)) 1
  obtain ⟨hx,hy⟩ := max_le_iff.mp hq
  obtain ⟨hg,hu⟩ := max_le_iff.mp hx
  obtain ⟨he,ho⟩ := max_le_iff.mp hy
  refine ⟨A,D,hg,by linarith,?_,?_,?_,?_,?_⟩
  · intro b bp
    have e := UpperLayout.absorb (by exact_mod_cast bp : (1:ℝ) ≤ b)
      (A:=0) (D:=A) (c:=128) (by simpa using hu)
    rw [neg_zero,zero_mul,exp_zero] at e
    linarith only [e]
  · intro b bp
    have e := UpperLayout.absorb (by exact_mod_cast bp : (1:ℝ) ≤ b)
      (A:=0) (D:=A) (c:=endpoint k*4) (by simpa using he)
    rw [neg_zero,zero_mul,exp_zero,mul_assoc] at e
    exact e
  · intro b bp
    have e := UpperLayout.absorb_power (by exact_mod_cast bp : (1:ℝ) ≤ b) ho
    rw [pow_one] at e
    exact e
  · intro b bp n hn m hm
    exact cost bp hm hc (factor_pos _ _).le (hA n hn)
  · intro b bp n hn
    exact epsilon bp (hD _ hn)

end Niceness.Audit.WindowRate
