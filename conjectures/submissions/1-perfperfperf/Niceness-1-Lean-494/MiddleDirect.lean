import MiddleEnergy
import AuxLegalDense

/-!
# The four-window estimate with a general contraction factor

We use Zeolite's window estimate denseAH and numerical estimate final_savingAH.
In the latter, the base controlling the cost is allowed to differ from the
actual alphabet size. This permits a fixed contraction on a block of digits.
-/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost
open Gowers Mid PhaseCode InjectiveSample
open AuxNiceness.C3.Cost.Carry
open scoped Classical BigOperators

theorem power_conversion {G : Type} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) :
    powerAE s f = Dual.cubePower s f := by
  rw [power_boxAH, Dual.cubePower, Dual.cubeMean]
  trans (𝔼 w : G × (Fin s → G), ∏ ω : Finset (Fin s), Dual.vertex f w.1 w.2 ω).re
  · rw [Fintype.expect_eq_sum_div_card, Complex.div_natCast_re]
    rfl
  rw [← univ_product_univ, expect_product]

variable {Y N B R W U V D Q Z T S b m M r c e n : ℕ}
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {k : ι}
set_option exponentiation.threshold 33000

theorem direct [NeZero b] [NeZero (b^m)] [NeZero (Y*N)]
    (yp : 224 ≤ Y) (yr : Y^2 ≤ R) (vp : 0 < V)
    (yb : Y*B=R^42) (nw : N=B*V*R^39) (wv : W=V*R^39)
    (room : R^32032 ≤ W) (dw : ∃ e, W=2^e)
    (base : BaseAG R W Q U) (hd : Y*N=b^m*D) (hz : Y*N=R^78*Q*Z)
    (sp : 256 ≤ S) (sr : S^100 ≤ R) (deg : 0 < T) (small : T ≤ S) (size : b^m ≤ S)
    (d : ι → BandAB (Y*N)) (hk : k ∈ I) (ne : 0 < (I.erase k).card)
    {P : (Fin b → ℂ) → Prop} {q : ℝ} (hq : 0 < q) (hqu : q ≤ 1)
    (hReady : Ready r q P) (hr : 4*(I.erase k).card+2 ∈ Icc 2 r)
    (f : ℕ → ℕ → ℂ) (hf : ∀ i a, a < b → ‖f i a‖ ≤ 1)
    {C : Finset ℕ} (hi : C ⊆ range m) (hc : ∀ i ∈ C, P (restrict f i))
    (he : e*n + 2 ≤ C.card)
    (g : TargetAH (Y*N) Q (b^m) U (wordW b m f) (d k))
    (sh : ∀ j ∈ I.erase k, shapeAH R W U (b^m) S (1/(32*T)) (d j))
    (Z₀ U₀ F : ℕ → ℂ) (hZ : ∀ i, ‖Z₀ i‖ ≤ 1) (hU : ∀ i, ‖U₀ i‖ ≤ 1)
    (hF : ∀ i, ‖F i‖ ≤ 1) (ξ : ℝ) {ε : ℝ} (ep : 0 ≤ ε) (eu : ε ≤ 1) (y : 1/(Y:ℝ) ≤ ε^4)
    (contr : (q^e)^40 * M ≤ 1)
    (ht : T^(40*(4*(I.erase k).card+2)) ≤ M^n)
    (budget : constantAH (4*(I.erase k).card)/3 ≤ ε^(4*2^(4*(I.erase k).card))*T) :
    ‖inputAB (Y:=Y) (K:=N) I d R (R^42*V) (R^3) Z₀ U₀ F ξ‖ ≤
      2*Y*(jumpsY (Y*N*R) Z₀).card+(Y*N*R:ℝ)*(39000*ε) := by
  let s := 4*(I.erase k).card
  have ps : 0 < S := by omega
  have su : S ≤ R := (Nat.le_self_pow (by decide : 100≠0) S).trans sr
  have tu : 1/(32*(T:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<32*T)]
    linarith [show (1:ℝ) ≤ T by exact_mod_cast deg]
  have m2 : b^m ≤ R^2 := size.trans (su.trans (Nat.le_self_pow (by decide) R))
  have t3 : T ≤ R^300 := small.trans (su.trans (Nat.le_self_pow (by decide) R))
  have edge : 32*(T:ℝ)*(1/(32*T)) ≤ 1 := by field_simp; exact le_rfl
  have h := denseAH yp yr vp yb nw wv room dw base hd hz sp sr (by positivity) tu
    (widthAI sp small deg size) m2 deg t3 edge d hk ne g sh Z₀ U₀ F hZ hU hF ξ
  have eq : powerAE (s+2) (wordW b m f) ≤ (q^e)^n := by
    rw [power_conversion]
    exact zword_energy hq hqu hReady hr f hf C hi hc he
  have a := rate_monoAH (τ := 1/(32*T)) eq R W T S (b^m) s Y
  have u := final_savingAH sr ps small deg size base.wp (pow_nonneg hq.le e)
    contr ht ep eu y budget
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.trans u) (by positivity)))

end Niceness.Audit.Core
