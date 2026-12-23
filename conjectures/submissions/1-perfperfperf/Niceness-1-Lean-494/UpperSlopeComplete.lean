import UpperSlopeSize
import UpperFees

/-!
# Upper cube arithmetic through the two-copy energy estimate

The only error term besides the target norm and the explicit powers
of the parameters contains the unshifted nuisance boundary counts.
-/
namespace Niceness.Audit.UpperSlope
open Finset Upper AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {X τ : ℝ} {R P Q K s S H D : ℕ} {x m d : ℤ}

def Blocks.cuts (z : Blocks P Q K s x) (R : ℕ) (τ : ℝ) :=
  ∑ j ∈ range (R^20), ∑ i ∈ range (R^20),
    Upper.cuts R τ (List.ofFn fun u => z.block u i j)

variable [NeZero Q] [NeZero K]

theorem Blocks.average (z : Blocks P Q K s x) (w : Window X P Q (R^20))
    (hr : Retained R P Q m d) (size : Size X τ R Q K S H)
    (wu : ∀ u, (z.W u:ℝ) ≤ 8*S^3*τ)
    (hd : Q=K*D) (hs : 0<s) (hp : 0<H) (tp : 0<τ) (tu : τ≤1)
    {f : ZMod K → ℂ} (hf : boundedAE f) (hv : Dual.gowersNorm (s+2) f ≤ τ) :
    (∑ j ∈ range (R^20), ∑ i ∈ range (R^20), score Q R s f (z.family X R m d j) i) ≤
    ((R^20:ℕ):ℝ)^2 * (Upper.constant s * τ + (s+2:ℝ)*9/X^2) +
    (2:ℝ)^s * (4*(((R^20:ℕ):ℝ)^2*ends s H 0 + z.cuts R τ)/R) := by
  have ad := z.admissible hr size (NeZero.pos K) wu
  have r := integrated (range (R^20)) (fun _ => 1) (z.family X R m d)
    (fun _ _ => by norm_num) (by linarith [hr.large]) hd size.sp hp tp tu size.permit hs
    (by positivity) (fun j _ => ad j) hf size.cost hv
  simp only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at r
  apply r.trans
  have e := sum_le_sum (s:=range (R^20)) (fun j _ => error_le (ad j))
  rw [sum_add_distrib,← mul_sum,← sum_div,← mul_sum,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul] at e
  apply (add_le_add le_rfl (e.trans (add_le_add le_rfl (z.bad m d w)))).trans_eq
  simp only [family,Blocks.cuts]
  ring

theorem Blocks.dyadic_average (z : Blocks P Q K s x) (w : Window S P Q (R^20))
    (p : Dyadic P) (q : Dyadic Q) (r : Dyadic R)
    (sr : S^1000 ≤ R) (sh : S^400 ≤ H) (ks : K ≤ S) (ws : ∀ u, z.W u ≤ S)
    (mf : ¬ (R:ℤ) ∣ m) (df : ¬ (R:ℤ) ∣ d)
    (hd : Q=K*D) (hs : 0<s) (tl : 1/(S:ℝ) ≤ τ) (tu : τ≤1)
    {f : ZMod K → ℂ} (hf : boundedAE f) (hv : Dual.gowersNorm (s+2) f ≤ τ) :
    (∑ j ∈ range (R^20), ∑ i ∈ range (R^20), score Q R s f (z.family S R m d j) i) ≤
    ((R^20:ℕ):ℝ)^2 * ((Upper.constant s + (s+2:ℝ)*9) * τ) +
    (2:ℝ)^s * (4*(((R^20:ℕ):ℝ)^2*ends s H 0 + z.cuts R τ)/R) := by
  have sp : 0<S := by exact_mod_cast w.xp
  have tp : 0<τ := lt_of_lt_of_le (by positivity) tl
  have hr := w.retained (Nat.cast_le.mpr ((Nat.le_self_pow (by decide) _).trans sr)) p q r mf df
  apply (z.average w hr (w.sized sr sh ks tl) (fun u => width_ok sp tl (ws u)) hd hs
    (lt_of_lt_of_le (by positivity) sh) tp tu hf hv).trans
  rw [add_mul (Upper.constant s)]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add le_rfl
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity)
    (le_self_pow₀ (by exact_mod_cast sp : 1 ≤ (S:ℝ)) (by decide : (2:ℕ) ≠ 0))).trans tl)
    (by positivity)

end
end Niceness.Audit.UpperSlope

#print axioms Niceness.Audit.UpperSlope.Blocks.dyadic_average
