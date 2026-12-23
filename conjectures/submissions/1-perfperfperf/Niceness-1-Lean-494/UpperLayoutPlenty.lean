import UpperLayoutMoment
import UpperLayoutBudget

/-!
# Upper block selection at fixed square length

A full bound on each genuine weighted four-copy sum. The common
Dirichlet choice u is arbitrary subject to its scale and closeness.
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 4000

variable {b L g t j s : ℕ} [NeZero b] {τ η lam D y : ℝ}

theorem Pick.plenty (p : Pick L g t j) (hb : 1000 ≤ b) (dy : UpperSlope.Dyadic b)
    (f h : WeightsAI b)
    (hv : Dual.gowersNorm (directions L g t j+2) (target h L g t j) ≤ Real.exp (-D*b))
    (cost : Budget b t D τ η y)
    {u : ℕ → ℕ} (sel : UpperSlope.Selection (b^g) (width b L g) (period b L g) u) :
    Bucket.Plenty (b^g) (width b L g) (period b L g) ((b^g)^20) u (central f h L g) y := by
  have bp := NeZero.pos b
  have rp := pow_pos bp g
  have nle : directions L g t j ≤ 4*count :=
    Nat.le_of_add_le_add_right (p.toScale.number j).2
  have rl := hb.trans (Nat.le_self_pow p.toScale.gp.ne' b)
  have base := p.toScale.base b
  intro d hd dl df a ha af
  have active : b^g ≤ u a*d :=
    ((Nat.le_self_pow (by decide : 20 ≠ (0:ℕ)) _).trans dl).trans
      (Nat.le_mul_of_pos_left _ (sel.pos a))
  have inside : width b L g*a+width b L g ≤ period b L g := by
    rw [base,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (mem_range.mp ha)
  have c := sel.cell rl (p.toScale.wide bp) base a ((pow_pos rp _).trans_le dl)
    (mem_range.mp hd).le
  apply (p.cell hb dy f h c inside active af df cost.lower cost.upper
    (hv.trans cost.norm) cost.ep (cost.small _ nle)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ cost.total
  have tp := (Real.exp_pos _).trans_le cost.norm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr nle) le_rfl) (by positivity))

theorem plenty (l : Scale (rootLen b) g t) (hb : 1000 ≤ b) (dy : UpperSlope.Dyadic b)
    {F : Circle.Masks b} (hf : ∀ i, Contour.Bounded (F i))
    {C : Finset (Fin b)} (hC : ∀ i ∈ C, Many.upper radius b s i)
    (hl : 0 < lam) (den : lam*b ≤ C.card) (hp : Many.PacketSmall order (lam/count) D C F)
    (cost : Budget b t D τ η y)
    {u : ℕ → ℕ} (sel : UpperSlope.Selection (b^g) (width b (rootLen b) g)
      (period b (rootLen b) g) u) :
    Bucket.Plenty (b^g) (width b (rootLen b) g) (period b (rootLen b) g) ((b^g)^20) u
      (central (Core.weights 0 F hf) (Core.weights s F hf) (rootLen b) g) y := by
  have cp : 0 < (C.card:ℝ) := lt_of_lt_of_le (by positivity) den
  obtain ⟨j,p,sz⟩ := l.choose C hC (card_pos.mp (Nat.cast_pos.mp cp))
  exact p.plenty hb dy _ _ (packet_target l hf hC sz den hp (by omega) (l.number j).2) cost sel

end Niceness.Audit.UpperLayout

#print axioms Niceness.Audit.UpperLayout.plenty
