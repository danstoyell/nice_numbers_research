import UpperSlopeDiscard
import UpperMass

/-!
# Uniform weighted bounds for the two arithmetic exclusions
-/
namespace Niceness.Audit.UpperSlope
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {R W P d : ℕ} {m : ℕ → ℕ}

theorem Selection.cell (h : Selection R W P m) (rl : 1000≤R) (room : R^20000≤W)
    (base : P=W*R^210) (a : ℕ) (dp : 0<d) (du : d ≤ R^25) :
    Upper.Cell R P W (m a*d) := by
  refine ⟨by omega,room,base.trans (Nat.mul_comm _ _),Nat.mul_pos (h.pos _) dp,?_⟩
  exact (Nat.mul_le_mul (h.cap _) du).trans_eq (by rw [← pow_add])

def cellWeight (R W P : ℕ) (m : ℕ → ℕ) (d a y : ℕ) :=
  Upper.weight R P (m a*d) (W*a) y

theorem Selection.mass_on (h : Selection R W P m) (rl : 1000≤R) (room : R^20000≤W)
    (base : P=W*R^210) (dp : 0<d) (du : d ≤ R^25) (I : Finset ℕ) :
    (∑ a ∈ I, ∑ y ∈ range W, cellWeight R W P m d a y) ≤ I.card * (2*(W:ℝ)) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a _ => (h.cell rl room base a dp du).mass (W*a)

theorem Selection.mass (h : Selection R W P m) (rl : 1000≤R) (room : R^20000≤W)
    (base : P=W*R^210) (dp : 0<d) (du : d ≤ R^25) :
    (∑ a ∈ range (R^210), ∑ y ∈ range W, cellWeight R W P m d a y) ≤ 2*(P:ℝ) := by
  apply (h.mass_on rl room base dp du _).trans_eq
  rw [card_range,base,Nat.cast_mul]
  ring

theorem Selection.discard_mass (h : Selection R W P m) (rl : 1000≤R) (room : R^20000≤W)
    (base : P=W*R^210) (dp : 0<d) (du : d ≤ R^25) :
    (∑ a ∈ discarded R m, ∑ y ∈ range W, cellWeight R W P m d a y) ≤ 1024*P/(R:ℝ) := by
  have rp : 0<R := by omega
  have wp : 0<W := lt_of_lt_of_le (pow_pos rp _) room
  apply (h.mass_on rl room base dp du _).trans
  apply (mul_le_mul_of_nonneg_right (h.discard_bound rl wp base) (by positivity : 0≤2*(W:ℝ))).trans_eq
  rw [base,Nat.cast_mul]
  ring

def badD (R : ℕ) := ((range (R^25)).filter fun d => d < R^20 ∨ R ∣ d).erase 0

theorem Selection.badD_mass (h : Selection R W P m) (rl : 1000≤R) (room : R^20000≤W)
    (base : P=W*R^210) :
    (∑ d ∈ badD R, ∑ a ∈ range (R^210), ∑ y ∈ range W, cellWeight R W P m d a y)
      ≤ 4*P*((R^25:ℕ):ℝ)/(R:ℝ) := by
  have rp : 0<R := by omega
  apply le_trans (b:=∑ _ ∈ badD R, 2*(P:ℝ))
  · apply sum_le_sum
    intro d hd
    obtain ⟨np,ht⟩ := mem_erase.mp hd
    exact h.mass rl room base (Nat.pos_of_ne_zero np) (mem_range.mp (mem_filter.mp ht).1).le
  rw [sum_const,nsmul_eq_mul]
  have c : ((badD R).card:ℝ) ≤ 2*((R^25:ℕ):ℝ)/(R:ℝ) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (discard_d rp)
  exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 2*(P:ℝ))).trans_eq (by ring)

end
end Niceness.Audit.UpperSlope
