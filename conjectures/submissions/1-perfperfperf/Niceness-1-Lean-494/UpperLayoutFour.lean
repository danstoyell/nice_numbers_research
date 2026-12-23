import UpperLayoutCopy

/-! Fourfold block products in the exact order used in the cell estimate. -/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 4000

variable {b L g t j : ℕ} [NeZero b]

abbrev directions (L g t j : ℕ) := 4 * (others L g t j).card

def enumerate (L g t j : ℕ) : Fin (directions L g t j) ≃ (↥(others L g t j) × Fin 4) :=
  (Fintype.equivFinOfCardEq (by simp [directions,mul_comm])).symm

def bands (f h : WeightsAI b) (L g t j : ℕ) (u : Fin (directions L g t j)) : Upper.Band :=
  let c := enumerate L g t j u
  copy (list f h L g t c.1.val) c.2

theorem bands_valid (f h : WeightsAI b) (l : Scale L g t) (j : ℕ) (u : Fin (directions L g t j)) :
    (bands f h L g t j u).Valid (b^g) (period b L g) (b^top L g t j)
      (b^digits L g t j) (b^t) :=
  copy_valid (valid l f h (enumerate L g t j u).1.property) _

theorem multi (f h : WeightsAI b) (L g t j P x v i k z : ℕ) :
    (∏ u, (bands f h L g t j u).factor P x v i k z) =
      ∏ a ∈ others L g t j,
      (Bucket.pair (read (list f h L g t a)) v (x+z+P*i) *
      conj (Bucket.pair (read (list f h L g t a)) v (x+z+P*k))) := by
  let G := fun c : (↥(others L g t j) × Fin 4) =>
    (copy (list f h L g t c.1.val) c.2).factor P x v i k z
  apply (Fintype.prod_equiv (enumerate L g t j) _ G (fun _ => rfl)).trans
  rw [Fintype.prod_prod_type]
  simp only [G,copies]
  exact prod_attach (others L g t j) (fun a =>
    Bucket.pair (read (list f h L g t a)) v (x+z+P*i) *
    conj (Bucket.pair (read (list f h L g t a)) v (x+z+P*k)))

theorem four (f h : WeightsAI b) (p : Pick L g t j) (P x v i k z : ℕ) :
    Upper.originalFour P (b^top L g t j) (bands f h L g t j) (target h L g t j)
      x v k i z =
      Bucket.pair (central f h L g) v (x+z+P*i) *
        conj (Bucket.pair (central f h L g) v (x+z+P*k)) := by
  let I := indices L g t
  let F := fun a =>
    Bucket.pair (read (list f h L g t a)) v (x+z+P*i) *
      conj (Bucket.pair (read (list f h L g t a)) v (x+z+P*k))
  have hj : Sum.inr j ∈ I := inr_mem_disjSum.mpr p.piece
  have e : F (.inr j) = Bucket.pair (targetDigit (b^top L g t j) (target h L g t j)) v
      (x+z+P*i) * conj (Bucket.pair (targetDigit (b^top L g t j) (target h L g t j)) v
      (x+z+P*k)) := by
    simp only [F,Bucket.pair,target_read]
  rw [Upper.originalFour,multi,actual_target,actual_target,← e]
  change (∏ a ∈ I.erase (.inr j), F a) * F (.inr j) = _
  rw [prod_erase_mul _ _ hj]
  simp only [F,I,Bucket.pair,central_eq f h p.toScale,prod_mul_distrib,map_prod,map_mul]

end Niceness.Audit.UpperLayout
