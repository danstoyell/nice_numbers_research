import ManyLayer

/-! # Combining all the layers before applying the floor elimination -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row FloorRow
open scoped BigOperators

def byCoordinate (X G : Type) : (r : ℕ) → Aux (X → G) r ≃ (X → Aux G r)
  | 0 => Equiv.ofUnique Unit (X → Unit)
  | r+1 =>
    let e := byCoordinate X G r
    { toFun := fun (a : Aux (X → G) r × (X → G)) x => (e a.1 x,a.2 x)
      invFun := fun (g : X → Aux G r × G) => (e.symm fun x => (g x).1, fun x => (g x).2)
      left_inv := fun a => by
        change Aux (X → G) r × (X → G) at a
        exact Prod.ext (e.symm_apply_apply _) rfl
      right_inv := fun g => by
        change X → Aux G r × G at g
        funext x
        exact Prod.ext (congrFun (e.apply_symm_apply (fun i => (g i).1)) x) rfl }

variable {X G U : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G]
    {r b R M : ℕ} [NeZero b]

omit [AddCommGroup G] in
theorem independent (Y : X → Aux G r → G → ℂ) (x : X → G) :
    (∏ i, 𝔼 a, Y i a (x i)) =
      𝔼 a, ∏ i, Y i (byCoordinate X G r a i) (x i) := by
  rw [Fintype.expect_equiv (byCoordinate X G r) _ (fun a => ∏ i, Y i (a i) (x i)) (fun _ => rfl)]
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
    Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow]

omit [NeZero b] [DecidableEq X] in
theorem group_rows (P : X → Polynomial ℝ) (F : Unit → ℤ → ℂ)
    (Y : X → Aux (ZMod b) r → ZMod b → ℂ) (h : ∀ i, Layer r (Y i)) :
    Grouped b P F r (fun a z =>
      (∏ i, Y i (byCoordinate X (ZMod b) r a i) (digits b P z i)) * F () z) := by
  induction r with
  | zero =>
    simp only [Layer] at h
    rw [Grouped]
    funext a z
    simp only [h,prod_const_one,one_mul]
    rfl
  | succ r ih =>
    simp only [Layer] at h
    choose Z f hZ hf he using h
    rw [Grouped]
    refine ⟨_,fun a w => ∏ i, f i (byCoordinate X (ZMod b) r a i) (w i),?_,ih Z hZ,?_⟩
    · intro a w
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _ _ _)
    intro a w z
    rw [←mul_assoc,←prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => he i _ _ _

theorem eliminate_layers [Fintype U] [Nonempty U] {S : Set ℤ} {h : U → ℤ}
    {P : X → Polynomial ℝ} (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    {F : Unit → ℤ → ℂ} (hf : Mask F S)
    (Y : X → Aux (ZMod b) r → ZMod b → ℂ) (hY : ∀ i, Layer r (Y i)) :
    ‖𝔼 z : Fin R, (∏ i, 𝔼 a, Y i a (digits b P z.val i)) * F () z.val‖ ≤
      envelope R M h (Depth.totalDirections r) F := by
  have hm := remove_grouped_floors hp hw hR hh hf (group_rows P F Y hY)
  rw [expect_comm] at hm
  simp_rw [←expect_mul, ←independent] at hm
  exact hm

end Niceness.Audit.Many
