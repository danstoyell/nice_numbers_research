import ManyX
import ManyAngles

/-! # Uniform frequency estimate for a strip or a pair of windows -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl Progression AuxNiceness.C3.Cost.Mid JointHeight
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {K P T : ℝ} {n N R j : ℕ} {a : ℤ}
    {u B C : I → ℝ} {ps : ℕ → List LawAE}
    {w : ∀ x, I → Path (ps x).length} {S : Finset ℕ}

theorem mode_bound (hk : 100 ≤ K) (hN : K^(charge n) ≤ N) (hR : K^(charge n) ≤ R)
    (hs : S ⊆ range N) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (ha : a ≠ 0) (hj : j = 2 ∨ j = 3) (hP : 0 < P) (hT : 0 < T)
    (hscale : 2*(K^(charge n)/R)*T < P*(N:ℝ)^(j-1))
    (hsmall : 6*K^(charge n)*P*(|(a:ℝ)|/T+|perturb j u B C|) < 1)
    (hgap : |perturb j u B C| ≤ 1/(2*T) ∨ ∃ (d : ℕ) (U : ℝ) (z : ℤ),
      a.natAbs < d ∧ 0 < U ∧ T = d*U ∧ perturb j u B C = (z:ℝ)/U)
    (w : ∀ x, I → Path (ps x).length) :
    (∑ x ∈ S, integrated R (angle j P T a x) P (fun i => (x:ℝ)+u i) B C (ps x) (w x)) ≤
      (N:ℝ)/K := by
  have kp : 0 < K := by linarith
  have np : 0 < (N:ℝ) := (pow_pos kp _).trans_le hN
  rw [le_div_iff₀ kp,mul_comm]
  by_contra! h
  obtain ⟨q,hq,hu,h₁,h₂⟩ := detect_x (w := w) hk hN hR hs hl hp
    (fun x _ => outer_polynomial hj P T a u B C x) h.le
  apply separated_test ha hq hu hj hP hT (by positivity) hscale hsmall hgap
  rcases hj with rfl|rfl
  · simpa only [candidate,ite_true,show 2-1=1 by decide,pow_one] using h₁
  · simpa only [candidate,ite_true,show 3-1=2 by decide] using h₂

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.mode_bound
