import UpperLayoutRate
import ProgressionAllowance

/-! Uniform exponential choices for a finite family of window estimates. -/
noncomputable section
namespace Niceness.Audit.WindowRate
open Finset Real

def rate (B C F : ℝ) (k : ℕ) := UpperLayout.price B F k + 4*C*k
def extra (A : ℝ) (n : ℕ) := ((n:ℝ)+1)*A + |(64:ℝ)^n|
def target (B : ℝ) (b : ℕ) := exp (-B*b)^4/6

theorem cost {b m k : ℕ} {B C F A : ℝ} (hb : 1 ≤ b) (hm : m ≤ b)
    (hc : 1 ≤ C) (hf : 0 ≤ F) (ha : rate B C F k ≤ A) :
    (C^(4*m))^k * (F*exp (-A*b)) ≤ (target B b)^k := by
  have hn : 0 ≤ C := zero_le_one.trans hc
  have c : (C^(4*m))^k ≤ exp (4*C*k*b) := by
    apply (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hc (Nat.mul_le_mul_left 4 hm)) k).trans
    have e : C ≤ exp C := by linarith [add_one_le_exp C]
    apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hn e (4*b)) k).trans_eq
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1
    push_cast;ring
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
  rw [mul_left_comm,← exp_add,show 4*C*k*b + -A*b = -(A-4*C*k)*b by ring]
  apply UpperLayout.absorb_power (by exact_mod_cast hb)
  unfold rate at ha
  linarith

theorem epsilon {b n : ℕ} {A D : ℝ} (hb : 1 ≤ b) (hd : extra A n ≤ D) :
    exp (-D*b) ≤ exp (-A*b)*(exp (-A*b)/64)^n := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,
    ← exp_nat_mul,← exp_add]
  apply (UpperLayout.absorb (by exact_mod_cast hb : (1:ℝ)≤b) hd).trans_eq
  congr 1
  ring

theorem maximize (N : ℕ) (f : ℕ → ℝ) (L : ℝ) :
    ∃ A, L ≤ A ∧ ∀ n ≤ N, f n ≤ A := by
  obtain ⟨i,_,h⟩ := exists_max_image (range (N+1)) f ⟨0,mem_range.mpr (by omega)⟩
  exact ⟨max L (f i),le_max_left _ _,fun n hn =>
    (h n (mem_range.mpr (by omega))).trans (le_max_right _ _)⟩

end Niceness.Audit.WindowRate
