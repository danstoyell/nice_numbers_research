import MiddleEstimate
import TwoProducts

/-! Translate the joint digit mask to the two words in the four-window estimate. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real SparseWork AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {b s n : ℕ} [NeZero b] {F : Circle.Masks b}

def extend (F : Circle.Masks b) (i d : ℕ) :=
  if hi : i < b then F ⟨i,hi⟩ ⟨d%b,Nat.mod_lt _ (NeZero.pos b)⟩ else 0

theorem represents (F : Circle.Masks b) : Represents F 1 (extend F) := by
  intro w hw _
  rw [Contour.wordProduct, readList, hw, ← Fin.prod_univ_eq_prod_range, one_mul]
  apply prod_congr rfl
  intro i _
  simp only [extend, dite_eq_left i.isLt, Circle.sample]

def weights (s : ℕ) (F : Circle.Masks b) (hf : ∀ i, Contour.Bounded (F i)) : WeightsAI b where
  f i := extend F (s+i)
  cap i d _ := by unfold extend; split; exact hf _ _; simp

theorem restrict_weights (hf : ∀ i, Contour.Bounded (F i)) {i : ℕ} (hi : s+i < b) :
    restrict (b := b) (weights s F hf).f i = F ⟨s+i,hi⟩ := by
  funext d
  simp [restrict, weights, extend, hi, Nat.mod_eq_of_lt d.isLt]

omit [NeZero b] in
theorem raw_eq (f : WeightsAI b) (n r m : ℕ) :
    rawAI b 0 m r n f = digitsAJ b m f.f (n^r) := by
  simp only [rawAI, digitsAJ, zero_add]
  rfl

def band_test (s u _v : ℕ) : ℂ := if u = s then 1 else 0

theorem actual (hb : 2 ≤ b) (hf : ∀ i, Contour.Bounded (F i)) (s : ℕ) (α : ℝ) :
    ∑ n ∈ range (b^rootLen b), (if len b (n^2)=s then
      Contour.wordProduct F (Circle.sample b (word b 2 3 n)) else 0) *
      Weyl.interval b n * Niceness.C3.turnZ (α*n) =
    canonicalAI (weights 0 F hf) (weights s F hf) (band_test s) α := by
  unfold canonicalAI
  apply sum_congr rfl
  intro n _
  change _ = if len b (n^2) + len b (n^3) = b then
    band_test s (len b (n^2)) (len b (n^3)) * Niceness.C3.turnZ (α*n) *
      rawAI b 0 (len b (n^2)) 2 n (weights 0 F hf) *
      rawAI b 0 (len b (n^3)) 3 n (weights s F hf) else 0
  by_cases ht : len b (n^2)+len b (n^3) = b
  · rw [ite_eq_left ht, Weyl.interval, ite_eq_left ht, mul_one, raw_eq, raw_eq]
    by_cases hs : len b (n^2)=s
    · rw [ite_eq_left hs,band_test,ite_eq_left hs,original_formula hb ht (represents F),one_mul,one_mul]
      have e : (weights 0 F hf).f = extend F := by funext i; simp [weights]
      rw [e, show (weights s F hf).f = skip (extend F) s from rfl,hs]
      ring
    simp [band_test,hs]
  simp [Weyl.interval,ht]

end Niceness.Audit.Core
