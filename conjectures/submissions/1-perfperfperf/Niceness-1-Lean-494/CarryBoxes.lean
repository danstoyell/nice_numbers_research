import CarryRows

/-! # Two carry states with probability bounded below uniformly in b -/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators

variable {s b m : ℕ}

def width (s : ℕ) := (s+3)^2
def loss (s : ℕ) : ℝ := ((2:ℝ) * width s) ^ (s+1)

def raiseDigit (r : ℕ) (h : r+m ≤ b) (i : Fin m) : Fin b := ⟨r+i.val,by omega⟩

def box (s : ℕ) (x y : ℕ) (hx : x+m ≤ b) (hy : y+m ≤ b) : Draw s m ↪ Draw s b where
  toFun w := (raiseDigit x hx w.1,fun i => raiseDigit y hy (w.2 i))
  inj' := by
    intro v w he
    apply Prod.ext
    · exact Fin.ext (Nat.add_left_cancel (congrArg (fun w : Draw s b => w.1.val) he))
    · funext i
      exact Fin.ext (Nat.add_left_cancel (congrArg (fun w : Draw s b => (w.2 i).val) he))

theorem box_raw (x y : ℕ) (hx : x+m ≤ b) (hy : y+m ≤ b) (w : Draw s m) (A : Face s) :
    raw (box s x y hx hy w) A = x + A.card*y + raw w A := by
  simp [raw, box, raiseDigit, sum_add_distrib]
  ring

theorem raw_bound (hm : 0 < m) (w : Draw s m) {c : State s} (hc : legal c) (A : Face s) :
    raw w A + c A < (s+1)*m := by
  have h := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le (next_legal hm w hc A))
  have hs : A.card ≤ s := by simpa using card_le_univ A
  exact h.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs))

theorem width_bounds (hs : 0 < s) :
    s+1 ≤ width s ∧ s*(s+4) ≤ width s ∧ s+4+1 ≤ width s := by
  unfold width
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem boxes (hs : 0 < s) (hm : 0 < m) (hbm : width s * m ≤ b)
    {c : State s} (hc : legal c) :
    (∃ e : Draw s m ↪ Draw s b, ∀ w, next (e w) c = 0) ∧
    (∃ e : Draw s m ↪ Draw s b, ∀ w, next (e w) c = spike s) := by
  obtain ⟨h1,h2,h3⟩ := width_bounds hs
  have hl := (Nat.mul_le_mul_right m h1).trans hbm
  have hm' : 0+m ≤ b := by rw [Nat.succ_mul] at hl; omega
  constructor
  · refine ⟨box s 0 0 hm' hm',?_⟩
    intro w
    funext A
    rw [next, box_raw, mul_zero, zero_add, zero_add, Pi.zero_apply]
    exact Nat.div_eq_of_lt ((raw_bound hm w hc A).trans_le hl)
  let y := (s+4)*m
  let x := b-s*y
  have hy : y+m ≤ b := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ h3).trans hbm
  have ht : s*y ≤ b := by
    unfold y
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h2).trans hbm
  have hx : x+s*y=b := Nat.sub_add_cancel ht
  have hm1 : m ≤ s*y := (Nat.le_mul_of_pos_left _ (by omega : 0 < s+4)).trans
    (Nat.le_mul_of_pos_left _ hs)
  refine ⟨box s x y (by omega) hy,?_⟩
  intro w
  funext A
  rw [next, box_raw, spike]
  have hl' := (raw_bound hm w hc A).trans_le hl
  split
  · subst A
    rw [card_univ, Fintype.card_fin, hx, Nat.add_assoc]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · rename_i hn
    have hcard : A.card < s := by simpa using card_lt_card (ssubset_univ_iff.mpr hn)
    have h' := Nat.mul_le_mul_right y (Nat.succ_le_of_lt hcard)
    rw [Nat.succ_mul] at h'
    have h'' : (s+1)*m ≤ y := Nat.mul_le_mul_right m (by omega)
    exact Nat.div_eq_of_lt (by have := raw_bound hm w hc A; omega)

end Niceness.Audit.Carry
