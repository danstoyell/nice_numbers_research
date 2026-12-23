import IntegralFourier

/-!
# Multiplicative differences and uniform control of cube errors

The mean absolute deviation of the cube product from one is subadditive
under pointwise multiplication of phases. Replacing a fixed difference by
a quotient of two translated random differences then costs at most two.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℂ}

def UnitMask (f : G → ℂ) := ∀ x, ‖f x‖ = 1

def shift (h : G) (f : G → ℂ) := fun x => f (x+h)
def rev (f : G → ℂ) := fun x => conj (f x)
def diff (h : G) (f : G → ℂ) := fun x => f x * conj (f (x+h))

omit [Fintype G] in
theorem diff_unit (hf : UnitMask f) (h : G) : UnitMask (diff h f) := by
  intro x
  simp [diff, hf x, hf (x+h)]

omit [Fintype G] in
theorem diff_comm (h k : G) (f : G → ℂ) : diff h (diff k f) = diff k (diff h f) := by
  funext x
  simp only [diff, map_mul, starRingEnd_self_apply, add_right_comm x h k]
  ring

omit [Fintype G] in
theorem diff_mul (h : G) (f g : G → ℂ) : diff h (f*g) = diff h f * diff h g := by
  funext x
  simp only [diff, Pi.mul_apply, map_mul]
  ring

omit [Fintype G] in
theorem diff_shift (h k : G) (f : G → ℂ) :
    diff h (shift k f) = shift k (diff h f) := by
  funext x
  simp only [diff, shift, add_right_comm x h k]

omit [Fintype G] in
theorem diff_rev (h : G) (f : G → ℂ) : diff h (rev f) = rev (diff h f) := by
  funext x
  simp [diff, rev]

theorem cancel {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

omit [Fintype G] in
theorem diff_add (hf : UnitMask f) (h k : G) :
    diff (h+k) f = diff h f * shift h (diff k f) := by
  funext x
  simp only [diff, shift, Pi.mul_apply, ← add_assoc]
  nth_rw 1 [← mul_one (f x)]
  rw [← cancel (hf (x+h))]
  ring

omit [Fintype G] in
theorem diff_quot (hf : UnitMask f) (h k : G) :
    diff h f = diff (h+k) f * rev (shift h (diff k f)) := by
  rw [diff_add hf]
  funext x
  rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, rev, shift]
  rw [cancel (diff_unit hf k (x+h)), mul_one]

def cost : ℕ → (G → ℂ) → ℝ
  | 0, f => 𝔼 x, ‖1 - f x‖
  | n+1, f => 𝔼 h, cost n (diff h f)

theorem near_mul {a : ℂ} (ha : ‖a‖ = 1) (b : ℂ) :
    ‖1-a*b‖ ≤ ‖1-a‖ + ‖1-b‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans_eq ?_
  rw [show a-a*b = a*(1-b) by ring, norm_mul, ha, one_mul]

theorem cost_mul (n : ℕ) (hf : UnitMask f) (g : G → ℂ) :
    cost n (f*g) ≤ cost n f + cost n g := by
  induction n generalizing f g with
  | zero =>
    simp only [cost, Pi.mul_apply, ← expect_add_distrib]
    exact expect_le_expect fun x _ => near_mul (hf x) _
  | succ n ih =>
    simp only [cost, diff_mul, ← expect_add_distrib]
    exact expect_le_expect fun h _ => ih (diff_unit hf h) _

theorem cost_shift (n : ℕ) (h : G) (f : G → ℂ) : cost n (shift h f) = cost n f := by
  induction n generalizing f with
  | zero =>
    simp only [cost]
    exact Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  | succ n ih => simp only [cost, diff_shift, ih]

theorem cost_rev (n : ℕ) (f : G → ℂ) : cost n (rev f) = cost n f := by
  induction n generalizing f with
  | zero =>
    rw [cost, cost]
    apply expect_congr rfl
    intro x _
    rw [rev, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj, map_one]
  | succ n ih => simp only [cost, diff_rev, ih]

theorem cost_diff (n : ℕ) (hf : UnitMask f) (h : G) : cost n (diff h f) ≤ 2*cost (n+1) f := by
  have hs : 𝔼 k, cost n (diff (h+k) f) = cost (n+1) f := by
    rw [cost]
    exact Fintype.expect_equiv (Equiv.addLeft h) _ _ (fun _ => rfl)
  calc
    _ ≤ 𝔼 k, (cost n (diff (h+k) f) + cost n (diff k f)) := by
      apply le_expect univ_nonempty
      intro k _
      rw [diff_quot hf h k]
      exact (cost_mul n (diff_unit hf _) _).trans_eq (by rw [cost_rev, cost_shift])
    _ = _ := by rw [expect_add_distrib, hs, two_mul, cost]

def Flat : ℕ → ℝ → (G → ℂ) → Prop
  | 0, ε, f => cost 0 f ≤ ε
  | n+1, ε, f => ∀ h, Flat n ε (diff h f)

theorem flat_mono (n : ℕ) {ε δ : ℝ} (h : ε ≤ δ) (a : Flat n ε f) : Flat n δ f := by
  induction n generalizing f with
  | zero => exact le_trans a h
  | succ n ih => exact fun x => ih (a x)

theorem flat_of_cost (n : ℕ) (hf : UnitMask f) :
    Flat n (2^n * cost n f) f := by
  induction n generalizing f with
  | zero => simp [Flat]
  | succ n ih =>
    intro h
    apply flat_mono _ _ (ih (diff_unit hf h))
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_diff n hf h) (by positivity)

theorem flat_mul (n : ℕ) (hf : UnitMask f) {ε δ : ℝ} (a : Flat n ε f) (b : Flat n δ g) :
    Flat n (ε+δ) (f*g) := by
  induction n generalizing f g with
  | zero => exact (cost_mul 0 hf g).trans (add_le_add a b)
  | succ n ih =>
    intro h
    rw [diff_mul]
    exact ih (diff_unit hf h) (a h) (b h)

theorem flat_shift (n : ℕ) (h : G) {ε : ℝ} (a : Flat n ε f) : Flat n ε (shift h f) := by
  induction n generalizing f with
  | zero => rw [Flat, cost_shift]; exact a
  | succ n ih =>
    intro k
    rw [diff_shift]
    exact ih (a k)

end Niceness.Audit.Carry
