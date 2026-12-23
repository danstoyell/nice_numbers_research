import ManyGroup
import ManyCost

/-! # Eliminating actual products of bounded-cost masks
Each occurrence receives an independent shift tuple. All rows are
synchronized before any differences are taken.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row FloorRow
open scoped BigOperators

variable {X U : Type} [Fintype X] [Fintype U] [Nonempty U] {S : Set ℤ} {h : U → ℤ}
  {r b R M : ℕ} [NeZero b] {F : Unit → ℤ → ℂ} {P : X → Polynomial ℝ}

set_option maxHeartbeats 1000000 in
theorem eliminate_simple (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : Mask F S) {m : X → ZMod b → ℂ} (hm : ∀ i, Simple r (m i)) :
    ‖𝔼 z : Fin R, (∏ i, m i (digits b P z.val i)) * F () z.val‖ ≤
      envelope R M h (Depth.totalDirections r) F := by
  classical
  unfold Simple at hm
  choose J hJ Y hY he using hm
  let inst : ∀ i, Fintype (J i) := hJ
  let Q := fun i : Sigma J => P i.1
  have hq : Window Q S (1/2^(Depth.totalDirections r+3)) := fun i => hw i.1
  have key := eliminate_layers (b := b) (P := Q) (fun i => hp i.1) hq hR hh hf
    (fun i => Y i.1 i.2) (fun i => hY i.1 i.2)
  simp only [he]
  simp only [Fintype.prod_sigma] at key
  exact key

theorem eliminate (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : Mask F S) {f : X → ZMod b → ℂ} {C : ℝ}
    (_hc : 0 ≤ C) (hw' : ∀ i, Cost r C (f i)) :
    ‖𝔼 z : Fin R, (∏ i, f i (digits b P z.val i)) * F () z.val‖ ≤
      C ^ Fintype.card X * envelope R M h (Depth.totalDirections r) F := by
  classical
  unfold Cost at hw'
  choose J hJ c m hsum hm he using hw'
  let inst : ∀ i, Fintype (J i) := hJ
  let K := envelope R M h (Depth.totalDirections r) F
  have hK : 0 ≤ K := by
    unfold K
    cases Depth.totalDirections r <;> rw [envelope] <;> positivity
  let a := fun j : ∀ i, J i => ∏ i, c i (j i)
  let v := fun (j : ∀ i, J i) (z : Fin R) =>
    (∏ i, m i (j i) (digits b P z.val i)) * F () z.val
  have H : (∑ j, ‖a j‖) ≤ C ^ Fintype.card X := by
    have hh' : (∏ i, ∑ k, ‖c i k‖) ≤ ∏ _i : X, C :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (fun _ _ => hsum _)
    simpa only [a, norm_prod, prod_const, card_univ, Fintype.prod_sum] using hh'
  have eq (z : Fin R) : (∏ i, f i (digits b P z.val i)) * F () z.val = ∑ j, a j * v j z := by
    simp only [he,Fintype.prod_sum,prod_mul_distrib,sum_mul,a,v,mul_assoc]
  simp_rw [eq]
  rw [expect_sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right H hK)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [←mul_expect,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact eliminate_simple hp hw hR hh hf (m := fun i => m i (j i)) (fun i => hm i (j i))

def readDigit (b : ℕ) [NeZero b] (P : Polynomial ℝ) (z : ℤ) :=
  (ZMod.finEquiv b).symm (⌊P.eval (z : ℝ)⌋ : ZMod b)

theorem eliminate_fin (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : Mask F S) {f : X → Fin b → ℂ} {C : ℝ}
    (hc : 0 ≤ C) (hw' : ∀ i, Cost r C (f i)) :
    ‖𝔼 z : Fin R, (∏ i, f i (readDigit b (P i) z.val)) * F () z.val‖ ≤
      C ^ Fintype.card X * envelope R M h (Depth.totalDirections r) F := by
  cases b with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ b =>
    exact eliminate (b := b+1) hp hw hR hh hf (f := f) hc hw'

end Niceness.Audit.Many
