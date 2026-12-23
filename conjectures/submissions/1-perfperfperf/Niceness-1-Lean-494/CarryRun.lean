import CarryWord

/-!
# Concatenating digit operators and keeping track of active centers
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s b : ℕ} [NeZero b]

abbrev Masks (b : ℕ) := ℕ → Fin b → ℂ

def dropDigits (f : Masks b) (p : ℕ) : Masks b := fun j => f (j+p)

def run : ℕ → Masks b → (State s → ℂ) → State s → ℂ
| 0, _, v => v
| m+1, f, v => op (f 0) (run m (dropDigits f 1) v)

theorem run_many (m a : ℕ) (f : Masks b) :
    many (s := s) (m+a) f = run a f (many m (dropDigits f a)) := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    rw [← Nat.add_assoc, many_succ, run, ih]
    rfl

theorem run_mul (m : ℕ) (f : Masks b) (v : State s → ℂ) (z : ℂ) :
    run m f (fun c => v c * z) = fun c => run m f v c * z := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [run,run,ih]
    funext c
    simp only [op,expect_mul, mul_assoc]

theorem many_cap (m : ℕ) (f : Masks b) (hf : ∀ i, Contour.Bounded (f i)) :
    Cap (s := s) (many m f) := by
  induction m generalizing f with
  | zero => intro c _; rw [many_nil,norm_one]
  | succ m ih =>
    rw [many_succ]
    exact op_cap (hf _) (ih _ (fun _ => hf _))

theorem run_bound {m : ℕ} {f : Masks b} {R r : ℝ} {v : State s → ℂ} (hR : 0 < R)
    (hv : ∀ c, legal c → ‖v c‖ ≤ R)
    (h : ∀ w : State s → ℂ, Cap w → ∀ c, legal c → ‖run m f w c‖ ≤ r)
    (c : State s) (hc : legal c) : ‖run m f v c‖ ≤ r * R := by
  let w := fun c => v c / (R:ℂ)
  have hw : Cap w := by
    intro d hd
    rw [show w d = _ from rfl, norm_div,Complex.norm_of_nonneg hR.le, div_le_iff₀ hR, one_mul]
    exact hv d hd
  have he : (fun c => w c * (R:ℂ)) = v := by
    funext d
    exact div_mul_cancel₀ _ (by exact_mod_cast hR.ne')
  rw [← he,run_mul,norm_mul,Complex.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_right (h _ hw c hc) hR.le

def tally (m : ℕ) (P : ℕ → Prop) : ℕ := ∑ i ∈ range m, if P i then 1 else 0

theorem tally_le (m : ℕ) (P : ℕ → Prop) : tally m P ≤ m := by
  calc
    _ ≤ ∑ _i ∈ range m, 1 := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

theorem tally_shift (m a : ℕ) (P : ℕ → Prop) :
    tally m P ≤ a + tally (m-a) (fun j => P (j+a)) := by
  rcases le_total m a with h | h
  · exact (tally_le m P).trans (by omega)
  have he : tally m P = tally a P + tally (m-a) (fun j => P (j+a)) := by
    conv => lhs; rw [← Nat.add_sub_of_le h]
    rw [tally, sum_range_add]
    simp only [tally,add_comm a]
  rw [he]
  exact Nat.add_le_add_right (tally_le _ _) _

theorem tally_miss {m : ℕ} {P : ℕ → Prop} (h : ¬P 0) :
    tally (m+1) P = tally m (fun i => P (i+1)) := by
  simp only [tally, sum_range_succ',h,↓reduceIte,add_zero]

end Niceness.Audit.Carry
