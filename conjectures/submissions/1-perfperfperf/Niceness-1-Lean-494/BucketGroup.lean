import BucketExact

/-! A finite bucket identity for lifted shifted sums. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate Classical

variable {B H m S : ℕ} {u : ℕ → ℕ} {f : ℕ → ℂ}

def group (H : ℕ) (u : ℕ → ℕ) (f : ℕ → ℂ) (j i : ℕ) : ℂ :=
  if i < H ∧ j = u i then f i else 0

def collision (H : ℕ) (u : ℕ → ℕ) (i v : ℕ) : Prop :=
  i+v < H ∧ u i = u (i+v)

theorem regroup (h : ∀ i, u i < B) (g : ℕ → ℂ) :
    ∑ i ∈ range H, g (u i)*f i =
      ∑ j ∈ range B, g j*∑ i ∈ range H, group H u f j i := by
  simp_rw [mul_sum]
  rw [sum_comm (s := range B)]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem (u i) (mem_range.mpr (h i))]
  · simp [group,mem_range.mp hi]
  · intro j _ hj
    simp [group,hj]

theorem collides (h : ∀ i, u i < B) {i : ℕ} (hi : i < H) (v : ℕ) :
    ∑ j ∈ range B, (group H u f j i * conj (group H u f j (i+v))).re =
      if collision H u i v then (f i * conj (f (i+v))).re else 0 := by
  rw [sum_eq_single_of_mem (u i) (mem_range.mpr (h i))]
  · simp only [group,hi,and_self,ite_true,collision]
    by_cases hc : i+v < H ∧ u i = u (i+v)
    · simp only [hc,and_self,ite_true]
    · simp only [hc,ite_false,map_zero,mul_zero,Complex.zero_re]
  · intro j _ hj
    simp [group,hj]

theorem bound (h : ∀ i, u i < B) (g : ℕ → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1)
    (f : ℕ → ℂ) (hm : m*S ≤ H) :
    (S:ℝ)^2 * ‖∑ i ∈ range H, g (u i)*f i‖^2 ≤
    B * (4*(H:ℝ)*∑ d ∈ range S, ((S-d:ℕ):ℝ)*∑ i ∈ range H,
      if collision H u i (m*d) then (f i * conj (f (i+m*d))).re else 0) := by
  rw [regroup h g]
  have e := remove_weight (range B) g
    (fun j => ∑ i ∈ range H, group H u f j i) (fun i _ => hg i)
  rw [card_range] at e
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (S:ℝ)^2)).trans ?_
  rw [mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  have w (j : ℕ) := liftAB (group H u f j) (fun i hi => by simp [group,not_lt.mpr hi]) hm
  apply (sum_le_sum (s := range B) (fun j _ => w j)).trans
  rw [← mul_sum, sum_comm (s := range B)]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro d _
  rw [← mul_sum, sum_comm (s := range B)]
  congr 1
  exact sum_congr rfl fun _ hi => collides h (mem_range.mp hi) _

end Niceness.Audit.Bucket
