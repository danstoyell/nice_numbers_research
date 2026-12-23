import CarryInverse

/-!
# The digit transfer operator with all incoming and outgoing carries

We apply each row directly to an arbitrary bounded function of the next
state. Inputs are independent uniform digits. The admissibility condition
and carry update agree with the C3 digit construction.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

abbrev Face (s : ℕ) := Finset (Fin s)
abbrev Draw (s b : ℕ) := Fin b × (Fin s → Fin b)
abbrev State (s : ℕ) := Face s → ℕ

variable {s b : ℕ}

def legal (c : State s) : Prop := ∀ A, c A ≤ A.card
def raw (w : Draw s b) (A : Face s) := w.1.val + ∑ i ∈ A, (w.2 i).val
def next (w : Draw s b) (c : State s) : State s := fun A => (raw w A + c A) / b
def spike (s : ℕ) : State s := fun A => if A = univ then 1 else 0
def signed (A : Face s) (z : ℂ) := if Even A.card then z else conj z

theorem legal_zero : legal (0 : State s) := fun _ => Nat.zero_le _

theorem legal_spike (hs : 0 < s) : legal (spike s) := by
  intro A
  unfold spike
  split
  · subst A
    simpa
  · exact Nat.zero_le _

theorem next_legal (hb : 0 < b) (w : Draw s b) {c : State s} (hc : legal c) :
    legal (next w c) := by
  intro A
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  have ht : ∑ i ∈ A, (w.2 i).val ≤ A.card*(b-1) := by
    simpa using sum_le_card_nsmul A (fun i => (w.2 i).val) (b-1)
      (fun i _ => Nat.le_sub_one_of_lt (w.2 i).isLt)
  have h : A.card*(b-1+1)=A.card*b := by rw [Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold raw
  rw [Nat.succ_mul]
  have := w.1.isLt
  have := hc A
  omega

theorem signed_norm (A : Face s) (z : ℂ) : ‖signed A z‖ = ‖z‖ := by
  unfold signed
  split <;> simp

theorem signed_mul (A : Face s) (x y : ℂ) : signed A (x*y) = signed A x * signed A y := by
  unfold signed
  split <;> simp

theorem signed_dist (A : Face s) (x y : ℂ) : ‖signed A x - signed A y‖ = ‖x-y‖ := by
  unfold signed
  split
  · rfl
  · rw [← map_sub, RCLike.norm_conj]

variable [NeZero b]

open Fin.NatCast in
def digit (w : Draw s b) (c : State s) (A : Face s) : Fin b := ↑(raw w A + c A)

open Fin.NatCast in
theorem digit_eq (w : Draw s b) (c : State s) (A : Face s) :
    digit w c A = w.1 + ∑ i ∈ A, w.2 i + (c A : Fin b) := by
  unfold digit raw
  have hx (a : Fin b) : (a.val : Fin b) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have ha : (((∑ i ∈ A, (w.2 i).val) : ℕ) : Fin b) = ∑ i ∈ A, w.2 i := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih => rw [sum_insert hi, sum_insert hi, Nat.cast_add, hx, ih]
  rw [Nat.cast_add, Nat.cast_add, hx, ha]

theorem digit_uniform (c : State s) (A : Face s) (f : Fin b → ℝ) :
    𝔼 w : Draw s b, f (digit w c A) = 𝔼 x, f x := by
  open Fin.NatCast in
  rw [← univ_product_univ, expect_product, expect_comm]
  open Fin.NatCast in
  have he (h : Fin s → Fin b) : 𝔼 x, f (digit (x,h) c A) = 𝔼 x, f x := by
    simp only [digit_eq, add_assoc]
    exact Fintype.expect_equiv (Equiv.addRight ((∑ i ∈ A, h i) + (c A : Fin b))) _ _ (fun _ => rfl)
  simp_rw [he]
  exact Fintype.expect_const _

def one (f : Fin b → ℂ) (c : State s) (w : Draw s b) :=
  ∏ A, signed A (f (digit w c A))

def op (f : Fin b → ℂ) (v : State s → ℂ) (c : State s) :=
  𝔼 w : Draw s b, one f c w * v (next w c)

def Cap (v : State s → ℂ) := ∀ c, legal c → ‖v c‖ ≤ 1

variable {f : Fin b → ℂ} {v : State s → ℂ} {c : State s}

theorem one_norm (hf : UnitMask f) (c : State s) (w : Draw s b) : ‖one f c w‖ = 1 := by
  simp [one, norm_prod, signed_norm, hf _]

theorem one_le (hf : Contour.Bounded f) (c : State s) (w : Draw s b) : ‖one f c w‖ ≤ 1 := by
  rw [one, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => by rw [signed_norm]; exact hf _)

theorem op_le (hf : Contour.Bounded f) (v : State s → ℂ) (c : State s) :
    ‖op f v c‖ ≤ 𝔼 w : Draw s b, ‖v (next w c)‖ := by
  apply (Circle.norm_average _).trans
  apply expect_le_expect
  intro w _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (one_le hf c w)

theorem op_cap (hf : Contour.Bounded f) (hv : Cap v) : Cap (op f v) := by
  intro c hc
  exact (op_le hf _ _).trans (expect_le univ_nonempty fun w _ =>
    hv _ (next_legal (NeZero.pos b) w hc))

end Niceness.Audit.Carry
