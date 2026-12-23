import BucketGrid
import AuxLinearWords

/-! The cost of holding the two highest factors fixed on aligned intervals. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
variable {P H M W K A B T : ℕ} {Z f : ℕ → ℂ}

theorem freeze (hp : 0 < H) (div : H ∣ M) (hz : ∀ n, ‖Z n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ range M, Z n * f n) - ∑ n ∈ range M, Z (H*(n/H)) * f n‖ ≤
      2*H*(jumpsY M Z).card := by
  obtain ⟨L,rfl⟩ := div
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (freeze_errorAB hp L Z hz)
  apply sum_le_sum
  intro n hn
  have h : n/H < L := by
    rw [Nat.div_lt_iff_lt_mul hp,mul_comm]
    exact mem_range.mp hn
  rw [← sub_mul,norm_mul,freezeAB,ite_eq_left h]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf _)

def atBase (P W H : ℕ) (Z : ℕ → ℂ) (a j q : ℕ) := Z (W*a+H*j+P*q)

theorem assembleGrid (hp : 0 < H) (hw : W=H*B) (ha : P=W*A)
    (F U G Z : ℕ → ℂ) (K T : ℕ) :
    (∑ n ∈ range (P*T), Z (H*(n/H)) * product P K F U G n) =
      ∑ a ∈ range A, grid P K H B T F U G (atBase P W H Z a) (W*a) := by
  rw [complex_blocks]
  have split (g : ℕ → ℂ) : (∑ i ∈ range P, g i) =
      ∑ a ∈ range A, ∑ j ∈ range B, ∑ i ∈ range H, g (W*a+(H*j+i)) := by
    rw [ha,complex_blocks]
    simp_rw [hw,complex_blocks]
  simp_rw [split]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro q _
  rw [block,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show P*q+(W*a+(H*j+i))=W*a+H*j+i+P*q by omega]
  congr 2
  have e : W*a+H*j+P*q = H*(B*a+j+B*A*q) := by rw [ha,hw]; ring
  rw [show W*a+H*j+i+P*q = i+(W*a+H*j+P*q) by omega,e,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (mem_range.mp hi),zero_add]

end Niceness.Audit.Bucket
