import UpperGround
import UpperFour

/-! # The retained cell estimate for the genuine translated products -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

set_option maxRecDepth 4000
variable {R P Q W K S D m d p s : ℕ} {τ η : ℝ} [NeZero K] [NeZero Q]

theorem cell_actual {l : Fin s → Band} (hl : ∀ u, (l u).Valid R P Q K S)
    (w : UpperSlope.Window S P Q (R^20)) (cell : Cell R P W (m*d))
    (inside : p+W ≤ P) (active : R ≤ m*d)
    (pd : UpperSlope.Dyadic P) (qd : UpperSlope.Dyadic Q) (rd : UpperSlope.Dyadic R)
    (sr : S^1000 ≤ R) (ks : K ≤ S) (mf : ¬ R ∣ m) (df : ¬ R ∣ d)
    (hd : Q=K*D) (hs : 0<s) (tl : 1/(S:ℝ) ≤ τ) (tu : τ≤1/128)
    {f : ZMod K → ℂ} (hf : boundedAE f) (hv : Dual.gowersNorm (s+2) f ≤ τ)
    (ep : 0<η) (small : UpperSlope.coefficient s * τ ≤ η^(2^s)) :
    (∑ y ∈ range W, weight R P (m*d) p y *
      (∑ j ∈ range (R^20), ∑ i ∈ range (R^20),
        ‖∑ z ∈ range R, originalFour P Q l f (loc p y) (step R (m*d)) j i z‖))
    ≤ W * ((R^20:ℕ):ℝ)^2 * R * (3*η + ((s:ℝ)+4)*(3072*τ)) := by
  have ss : 32 ≤ S := by exact_mod_cast (show 32 ≤ (S:ℝ) by linarith [w.large])
  have h : Fit R P W (m*d) p S τ :=
    ⟨cell,inside,active,(Nat.le_self_pow (by decide) _).trans sr,cell.tau_lo ss sr tl,tu⟩
  have ht := target_of_retained (w.retained (m:=m) (d:=d) (Nat.cast_le.mpr h.size) pd qd rd
    (by exact_mod_cast mf) (by exact_mod_cast df)) (NeZero.pos K) (ks.trans h.size) hd
  have hc := UpperSlope.cell_mean (p:=p) (fun y => blocks l hl (loc p y) (step R (m*d)))
    w cell (h.controlled hl) pd qd rd sr ks (fun _ _ u => (hl u).wu) mf df hd hs tl
    (by linarith) hf hv ep small
  apply (ground (F:=fun y => originalFour P Q l f (loc p y) (step R (m*d)))
    (G:=linearFour P Q R p m d l f) (T:=R^20) cell.rp (weight_pos _ _ _ _)
    (fun _ hj _ hi _ hz => h.four_near ht hl hf hi hj hz)).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg R)) _).trans_eq
  push_cast
  ring
  
end Niceness.Audit.Upper

#print axioms Niceness.Audit.Upper.cell_actual
