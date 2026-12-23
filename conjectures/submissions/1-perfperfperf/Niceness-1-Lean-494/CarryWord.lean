import CarryGap

/-!
# The word cube factors through the independent digit operators

The digit splitting equivalence and arithmetic are adapted from
Niceness C3 Carries.lean, copyright (c) 2026 Dan Stoyell, MIT license
as reproduced in LICENSE-upstream.txt.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

def join (s m b : ℕ) :
    (Draw s b × Draw s m) ≃ Draw s (m*b) where
  toFun w := (finProdFinEquiv (w.2.1,w.1.1),fun j => finProdFinEquiv (w.2.2 j,w.1.2 j))
  invFun w := (((finProdFinEquiv.symm w.1).2,fun j => (finProdFinEquiv.symm (w.2 j)).2),
               ((finProdFinEquiv.symm w.1).1,fun j => (finProdFinEquiv.symm (w.2 j)).1))
  left_inv := by rintro ⟨⟨x,u⟩,⟨y,v⟩⟩;simp
  right_inv := by
    rintro ⟨x,u⟩
    exact Prod.ext (finProdFinEquiv.apply_symm_apply x)
      (funext fun j => finProdFinEquiv.apply_symm_apply (u j))

variable {s m b : ℕ}
theorem join_raw (x : Draw s b) (y : Draw s m) (A : Face s) :
    raw (join s m b (x,y)) A = raw x A + b*raw y A := by
  simp only [raw,join,Equiv.coe_fn_mk,finProdFinEquiv_apply_val,sum_add_distrib,← mul_sum]
  ring

variable [NeZero b]

def digAt (b : ℕ) [NeZero b] (x i : ℕ) : Fin b :=
  ⟨x / b^i % b, Nat.mod_lt _ (NeZero.pos b)⟩

def packet (m : ℕ) (f : ℕ → Fin b → ℂ) (x : Fin (b^m)) :=
  ∏ j ∈ range m, f j (digAt b x.val j)

def block {n : ℕ} (m : ℕ) (f : ℕ → Fin b → ℂ) (c : State s) (w : Draw s n) :=
  ∏ j ∈ range m, ∏ A : Face s, signed A (f j (digAt b (raw w A + c A) j))

def many (m : ℕ) (f : ℕ → Fin b → ℂ) (c : State s) :=
  𝔼 w : Draw s (b^m), block m f c w

theorem join_block (x : Draw s b) (y : Draw s (b^m)) (c : State s) (f : ℕ → Fin b → ℂ) :
    block (m+1) f c (join s (b^m) b (x,y)) =
      one (f 0) c x * block m (fun j => f (j+1)) (next x c) y := by
  unfold block one
  rw [prod_range_succ',mul_comm]
  congr 1
  · apply prod_congr rfl
    intro A _
    congr 2
    apply Fin.ext
    change (_ / _ % b) = ((raw x A + c A) % b)
    simp [join_raw,add_right_comm (raw x A) _ (c A)]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro A _
  congr 2
  apply Fin.ext
  simp only [digAt,next]
  rw [join_raw,add_right_comm (raw x A) _ (c A),pow_succ',← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (NeZero.pos b), add_comm _ (raw y A)]

theorem many_succ (f : ℕ → Fin b → ℂ) (m : ℕ) :
    many (s := s) (m+1) f = op (f 0) (many m (fun j => f (j+1))) := by
  funext c
  rw [many, pow_succ, ← Fintype.expect_equiv (join s (b^m) b)
    (fun w => block (m+1) f c (join s (b^m) b w)) _ (fun _ => rfl),
    ← univ_product_univ, expect_product, op]
  simp only [join_block, ← mul_expect, many]

theorem many_nil (f : ℕ → Fin b → ℂ) (c : State s) : many 0 f c = 1 := by
  simp only [many,block,range_zero,prod_empty,Fintype.expect_const]

theorem many_zero (f : ℕ → Fin b → ℂ) (s m : ℕ) :
    many m f (0 : State s) = Dual.cubeMean s (packet m f) := by
  rw [many, ← mean_zero]
  apply expect_congr rfl
  intro w _
  rw [block, prod_comm, one]
  apply prod_congr rfl
  intro A _
  have he (j : ℕ) (hj : j ∈ range m) :
      digAt b (digit w 0 A).val j = digAt b (raw w A + 0) j := by
    apply Fin.ext
    have hj' := mem_range.mp hj
    change ((raw w A + 0) % b^m) / b^j % b = (raw w A + 0) / b^j % b
    generalize raw w A + 0 = y
    rw [show b^m = b^(j+(m-j)) by congr 1; omega, pow_add,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega : m-j ≠ 0))]
  unfold packet signed
  by_cases h : Even A.card <;> simp only [h, ↓reduceIte, map_prod]
  all_goals
    apply prod_congr rfl
    intro j hj
    rw [he j hj]
    rfl

end Niceness.Audit.Carry
