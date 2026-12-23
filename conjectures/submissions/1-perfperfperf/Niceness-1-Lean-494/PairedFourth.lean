import PairedFirst
import PairedSecond

noncomputable section
namespace Niceness.Audit.Paired
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {P Q K Y R L S : ℕ} {U Z : ℕ → ℂ} {G : ℤ → ℂ} {δ : ℝ}

def meanBound (P Q R S Y : ℕ) (G : ℤ → ℂ) (δ : ℝ) : Prop :=
  (∑ d ∈ range S, ∑ v ∈ range Y, ∑ x ∈ range P, line P R (Q*d) v x G)
     ≤ (S:ℝ)*Y*P*R*δ

theorem two (hy : 0 < Y) (base : P = Y*K) (hq : 0 < Q) (hd : Y ∣ Q)
    (eq : P*R = Q*L) (hs : S ≤ L) (sp : 0<S)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hz : ∀ i, ‖Z i‖ ≤ 1)
    (hz' : ∀ i, K*R ≤ i → Z i = 0)
    (ξ : ℝ) (bound : meanBound P Q R S Y G δ) :
    ‖∑ n ∈ range (P*R), U (n%Q)*signal Y Z ξ G n‖^4 ≤ 32*((P:ℝ)*R)^4*δ := by
  have h (i) (hi : P*R ≤ i) : signal Y Z ξ G i = 0 := by
    have v : K*R ≤ i/Y := by rw [Nat.le_div_iff_mul_le hy,mul_comm,← mul_assoc,← base]; exact hi
    rw [signal,hz' _ v,zero_mul,zero_mul]
  have c := sum_le_sum (s:=range S) fun d _ =>
    second (R:=R) hy base ξ G (dvd_mul_of_dvd_left hd d) hz
  rw [← mul_sum] at c
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<S by positivity)
  apply (fourth hq eq hs sp hu h).trans
  apply (mul_le_mul_of_nonneg_left (c.trans
    (mul_le_mul_of_nonneg_left bound (by positivity))) (by positivity)).trans_eq
  rw [base]
  push_cast
  ring

end Niceness.Audit.Paired
