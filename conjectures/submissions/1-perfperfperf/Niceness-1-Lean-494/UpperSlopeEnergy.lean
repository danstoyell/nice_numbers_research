import UpperSlopeIntegrate
import UpperSlopeMass

/-! The finite form of the upper cube energy estimate on a retained cell. -/
namespace Niceness.Audit.UpperSlope
open Finset Upper AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {τ : ℝ} {R W P Q K s S D p m d : ℕ} [NeZero K] [NeZero Q]

def energy (z : ∀ y : ℕ, Blocks P Q K s (↑(p+y:ℕ))) (W R S m d : ℕ)
    (f : ZMod K → ℂ) :=
  ∑ y ∈ range W, Upper.weight R P (m*d) p y *
    (∑ j ∈ range (R^20), ∑ i ∈ range (R^20),
      Upper.score Q R s f ((z y).family S R m d j) i)

set_option exponentiation.threshold 2048 in
theorem cell_energy (z : ∀ y : ℕ, Blocks P Q K s (↑(p+y:ℕ))) (w : Window S P Q (R^20))
    (cell : Upper.Cell R P W (m*d)) (cuts : Controlled z (Upper.weight R P (m*d) p) R W τ)
    (pd : Dyadic P) (qd : Dyadic Q) (rd : Dyadic R)
    (sr : S^1000 ≤ R) (ks : K ≤ S) (ws : ∀ y ∈ range W, ∀ u, (z y).W u ≤ S)
    (mf : ¬ R ∣ m) (df : ¬ R ∣ d)
    (hd : Q=K*D) (hs : 0<s) (tl : 1/(S:ℝ) ≤ τ) (tu : τ≤1)
    {f : ZMod K → ℂ} (hf : boundedAE f) (hv : Dual.gowersNorm (s+2) f ≤ τ) :
    energy z W R S m d f ≤ W * ((R^20:ℕ):ℝ)^2 * (coefficient s * τ) := by
  have sp : 0<S := by exact_mod_cast w.xp
  have tp : 0<τ := lt_of_lt_of_le (by positivity) tl
  have e : ((S^400:ℕ):ℝ) ≤ τ * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_right tl (Nat.cast_nonneg _))
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),Nat.cast_pow,← pow_succ]
    exact_mod_cast (Nat.pow_le_pow_right sp (by decide : 400+1 ≤ 1000)).trans sr
  unfold energy
  apply combine cell.rp tp (fun _ => Upper.weight_pos _ _ _ _ _) (cell.mass p) (cut_sum z _ cuts) _ e
  intro y hy
  exact (z y).dyadic_average w pd qd rd sr le_rfl ks (ws y hy)
    (by exact_mod_cast mf) (by exact_mod_cast df) hd hs tl tu hf hv

end
end Niceness.Audit.UpperSlope

#print axioms Niceness.Audit.UpperSlope.cell_energy
