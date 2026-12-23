import BridgeNormalize

/-!
# Exact sparse comparisons on one length band
-/
noncomputable section
namespace Niceness.SparseWork
open Finset Audit Audit.Joint

variable {p : Params} {b n : ℕ} {F : Circle.Masks b} {c : ℂ} {f : Masks}

theorem original_formula (hb : 2 ≤ b) (hl : Circle.Valid b n) (rep : Represents F c f) :
    Contour.wordProduct F (Circle.sample b (word b 2 3 n)) =
      c * (digitsAJ b (len b (n^2)) f (n^2) *
        digitsAJ b (len b (n^3)) (skip f (len b (n^2))) (n^3)) := by
  rw [rep,word,read_append,read_digits hb,read_digits hb]
  · rfl
  · rw [word,List.length_append]; exact hl
  · intro d hd
    rcases List.mem_append.mp hd with h|h <;> exact Nat.digits_lt_base hb h

theorem shifted_formula (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hl : Circle.Valid b n)
    (hr : Room p b n) (rep : Represents F c f) :
    Circle.shiftedProjection p b n F =
      c * (projectedAL (spectrum p b) b (guard p b) (width p b n 2) f (n^2) *
        projectedAL (spectrum p b) b (guard p b) (width p b n 3)
          (skip f (len b (n^2))) (n^3)) := by
  rw [←patched_sum,←patched_sum,sum_mul_sum,mul_sum,Circle.shiftedProjection,strings,sum_product]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have hvl : (rewritten p b n (y,z)).length = b := by
    rw [rewritten,List.length_append,Circle.splice_length hr.1,Circle.splice_length hr.2]
    exact hl
  have hvd : ∀ d ∈ rewritten p b n (y,z), d < b := by
    intro d hd
    rcases List.mem_append.mp hd with h|h <;> exact splice_valid p hb n _ _ d h
  rw [rep _ hvl hvd,factor_weight p hf,rewritten,read_append,Circle.splice_length hr.1,
    read_splice hb hr.1,read_splice hb hr.2]
  simp only [core]
  ring

theorem compare_formula (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hl : Circle.Valid b n)
    (hr : Room p b n) (rep : Represents F c f) {m : ℕ}
    (hm : Circle.Valid b m) (he : len b (n^2) = len b (m^2)) :
    Contour.wordProduct F (Circle.sample b (word b 2 3 n)) - Circle.shiftedProjection p b n F =
      c * compareAt p b (len b (m^2)) (len b (m^3)) f (skip f (len b (m^2))) n := by
  have he' : len b (n^3) = len b (m^3) := by unfold Circle.Valid at *; omega
  rw [original_formula hb hl rep,shifted_formula hf hb hl hr rep,←mul_sub]
  simp only [compareAt,width,he,he']

end Niceness.SparseWork
