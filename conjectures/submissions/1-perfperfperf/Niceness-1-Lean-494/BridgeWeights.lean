import BridgeInput
import PermProjection

/-!
# The complex joint kernel factors into the two one-word projections
-/
noncomputable section
namespace Niceness.SparseWork
open Finset C3 Audit Audit.Joint
open scoped ComplexConjugate

def weight1 (Θ : Finset ℝ) (V y z : ℕ) : ℂ :=
  (∑ x ∈ Θ, turnZ (x*y) * conj (turnZ (x*z))) / V

theorem project_weights (Θ : Finset ℝ) (V y : ℕ) (f : ℕ → ℂ) :
    (∑ z ∈ range V, weight1 Θ V y z * f z) = projectAJ Θ V f y := by
  simp only [projectAJ, weight1, div_mul_eq_mul_div, sum_mul, ← mul_div_assoc, mul_sum]
  rw [← sum_div, ← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  ring

theorem factor_weight (p : Params) {b : ℕ} (hf : b ∈ powTwoFamily) (n : ℕ) (z : ℕ × ℕ) :
    Circle.complexWeight p b n z =
      weight1 (spectrum p b) (b^width p b n 2) (core p b n 2) z.1 *
      weight1 (spectrum p b) (b^width p b n 3) (core p b n 3) z.2 := by
  have hin : Set.InjOn Joint.freq ↑(fractions p b) := by
    intro u hu v hv eq
    have a := fraction_props hf hu
    have c := fraction_props hf hv
    exact reduced_unique a.1 c.1 a.2.1 c.2.1 eq
  rw [Circle.complexWeight,weight1,weight1,spectrum,sum_image hin,sum_image hin,
    div_mul_div_comm,sum_mul_sum,allFrequencies,sum_product,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,pow_add,Nat.cast_pow,Nat.cast_pow]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [phasePair,center,neg_add,wave_add,← turn_neg]
  unfold Joint.wave turnZ
  ring

def readList (f : Masks) (w : List ℕ) :=
  ∏ i ∈ range w.length, f i ((w[i]?).getD 0)

def skip (f : Masks) (s : ℕ) : Masks := fun i => f (s+i)

theorem read_append (f : Masks) (v w : List ℕ) :
    readList f (v++w) = readList f v * readList (skip f v.length) w := by
  simp only [readList,List.length_append,prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [List.getElem?_append_left (mem_range.mp hi)]
  · apply prod_congr rfl
    intro i _
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl

theorem read_digits {b : ℕ} (hb : 2 ≤ b) (f : Masks) (x : ℕ) :
    readList f (Nat.digits b x) = digitsAJ b (len b x) f x := by
  exact prod_congr rfl fun i _ => by
    rw [← List.getD_eq_getElem?_getD,Nat.getD_digits _ _ hb]; rfl

theorem read_low (b y k : ℕ) (f : Masks) :
    readList f (lowDigits b y k) = digitsAJ b k f y := by
  simp only [readList,lowDigits,List.length_map,List.length_range,digitsAJ]
  apply prod_congr rfl
  intro i hi
  rw [List.getElem?_map,List.getElem?_range (mem_range.mp hi)]
  rfl

def patched (b a m : ℕ) (f : Masks) (x y : ℕ) :=
  digitsAJ b a f x * digitsAJ b m (skip f a) y *
    digitsAJ b a (skip f (a+m)) (x/b^(a+m))

theorem read_splice {p : Params} {b n j : ℕ} (hb : 2 ≤ b)
    (h : 2*guard p b ≤ len b (n^j)) (f : Masks) (y : ℕ) :
    readList f (splice p b n j y) =
      patched b (guard p b) (width p b n j) f (n^j) y := by
  let v := Nat.digits b (n^j)
  let a := guard p b
  let m := width p b n j
  have hv : a+m+a = v.length := by unfold v a m width len; unfold len at h; omega
  have left : (v.take a).length = a := by rw [List.length_take]; omega
  have right : (v.drop (a+m)).length = a := by rw [List.length_drop]; omega
  have lo : readList f (v.take a) = digitsAJ b a f (n^j) := by
    rw [readList,left]
    apply prod_congr rfl
    intro i hi
    rw [List.getElem?_take_of_lt (mem_range.mp hi), ← List.getD_eq_getElem?_getD]
    unfold v
    rw [Nat.getD_digits _ _ hb]
    rfl
  have up : readList (skip f (a+m)) (v.drop (a+m)) =
      digitsAJ b a (skip f (a+m)) (n^j/b^(a+m)) := by
    rw [readList,right,digitsAJ]
    apply prod_congr rfl
    intro i _
    rw [List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    unfold v
    rw [Nat.getD_digits _ _ hb,dig,Nat.div_div_eq_div_mul,pow_add]
  change readList f (v.take a ++ lowDigits b y m ++ v.drop (a+m)) = _
  rw [read_append, read_append, left, lo, read_low,
    List.length_append,left,show (lowDigits b y m).length = m by simp [lowDigits],up]
  rfl

theorem patched_sum (Θ : Finset ℝ) (b a m : ℕ) (f : Masks) (x : ℕ) :
    (∑ y ∈ range (b^m), weight1 Θ (b^m) (x/b^a%b^m) y * patched b a m f x y) =
      projectedAL Θ b a m f x := by
  rw [projectedAL, ← project_weights, mul_sum,sum_mul]
  apply sum_congr rfl
  intro y _
  unfold patched skip
  ring

end Niceness.SparseWork
