import UpperLayoutBudget

/-!
# A single exponential rate for every possible target block

The number of directions is bounded independently of b. Maximization
is inside an existence proof at an arbitrary finite cutoff.
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset Real

theorem absorb {A c D x : ℝ} (hx : 1 ≤ x) (h : A + |c| ≤ D) :
    c*exp (-D*x) ≤ exp (-A*x) := by
  have z := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ x)
  have u := le_mul_of_one_le_right (abs_nonneg c) hx
  have a : c ≤ exp |c| := by linarith [le_abs_self c,add_one_le_exp |c|]
  apply (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

def price (A c : ℝ) (k : ℕ) := k*(4*A) + |c*6^k|

theorem absorb_power {A c D x : ℝ} {k : ℕ} (hx : 1≤x) (h : price A c k ≤ D) :
    c * exp (-D*x) ≤ (exp (-A*x)^4/6)^k := by
  rw [div_pow,le_div_iff₀ (by positivity),← exp_nat_mul,← exp_nat_mul]
  convert absorb hx (show k*(4*A) + |c*6^k| ≤ D from h) using 1
  · ring
  congr 1
  push_cast
  ring

theorem uniform (A : ℝ) (N : ℕ) :
    ∃ L : ℝ, ∀ D, L ≤ D → ∀ x : ℝ, 1 ≤ x → ∀ n ≤ N,
      UpperSlope.coefficient n * exp (-D*x) ≤ (exp (-A*x)^4/6)^(2^n) := by
  let f := fun n : ℕ => price A (UpperSlope.coefficient n) (2^n)
  obtain ⟨k,_,e⟩ := exists_max_image (range (N+1)) f ⟨0,mem_range.mpr (by omega)⟩
  exact ⟨f k,fun _ h _ hx n hn => absorb_power hx ((e n (mem_range.mpr (by omega))).trans h)⟩

theorem lower_of_exp {D : ℝ} {b R : ℕ} (h : exp (D*b) ≤ R) :
    1/(R:ℝ) ≤ exp (-D*b) := by
  rw [neg_mul,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) h

theorem rate {B : ℝ} (hB : 0<B) :
    ∃ D : ℝ, 0<D ∧ ∀ b : ℕ, 1≤b →
      let y := exp (-(B+10)*b)
      let τ := exp (-D*b)
      (∀ t : ℕ, exp (D*b) ≤ (b^t:ℕ) → Budget b t D τ (y^4/6) y) ∧
      ∀ R : ℕ, exp (D*b) ≤ R → 1/(R:ℝ) ≤ y^4 := by
  let A := B+10
  have ap : 0<A := by unfold A;linarith
  obtain ⟨L,hL⟩ := uniform A (4*count)
  let C := ((4*count:ℕ)+4:ℝ)*6144
  have cp : 0 ≤ C := by unfold C;positivity
  let D := max L (4*A+128+C)
  have dl : 4*A+128+C ≤ D := le_max_right _ _
  refine ⟨D,by linarith,?_⟩
  intro b hb y τ
  have bx : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have cap : τ ≤ 1/128 := by
    have e := absorb (A:=0) (c:=128) (D:=D) bx (by rw [abs_of_pos (by norm_num)];linarith)
    rw [neg_zero,zero_mul,exp_zero] at e
    unfold τ
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact e
  have e : C*τ ≤ y^4 := by
    have e := absorb (A:=4*A) (c:=C) (D:=D) bx (by rw [abs_of_nonneg cp];linarith)
    unfold y
    rw [← exp_nat_mul]
    apply e.trans_eq
    congr 1
    unfold A;push_cast;ring
  constructor
  · intro t ht
    refine ⟨le_rfl,lower_of_exp ht,cap,by unfold y;positivity,
      hL D (le_max_left _ _) b bx,?_⟩
    unfold C at e
    linear_combination e/2
  intro R hr
  apply (lower_of_exp hr).trans
  apply le_trans _ e
  exact le_mul_of_one_le_left (exp_pos _).le (by unfold C;linarith [Nat.cast_nonneg (α:=ℝ) (4*count)])

end Niceness.Audit.UpperLayout

#print axioms Niceness.Audit.UpperLayout.rate
