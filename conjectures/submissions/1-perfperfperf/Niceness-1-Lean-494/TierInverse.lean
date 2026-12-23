import TierAll
import WeylMasks
noncomputable section
namespace Niceness.SparseWork
open Finset Real C3 Audit.Weyl
open scoped ComplexConjugate

def tone (A i j : ℕ) := turnZ ((i:ℝ)/A*j)

theorem tone_root (A i j : ℕ) : tone A i j = rootZ A ^ (j*i) := by
  rw [tone,turnZ,rootZ,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem invert {A i : ℕ} (h : i < A) (f : ℕ → ℂ) :
    (∑ r ∈ range A, fourierAL A f r * tone A r i) = f i := by
  have hA : 0 < A := by omega
  simp only [fourierAL, div_eq_mul_inv, sum_mul]
  rw [sum_comm, sum_eq_single_of_mem i (mem_range.mpr h)]
  · have e (r : ℕ) : f i * conj (turnZ (((r:ℝ) * (A:ℝ)⁻¹)*i)) * (A:ℂ)⁻¹ * tone A r i =
        (f i * (A:ℂ)⁻¹) * (rootZ A ^ (i*r) * conj (rootZ A ^ (i*r))) := by
      rw [← div_eq_mul_inv]
      change f i * conj (tone A r i) * _ * _ = _
      rw [tone_root];ring
    simp_rw [e]
    rw [← mul_sum,root_orthogonal hA h h,ite_eq_left rfl,mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hA.ne'),mul_one]
  · intro j hj hn
    have e (r : ℕ) : f j * conj (turnZ (((r:ℝ) * (A:ℝ)⁻¹)*j)) * (A:ℂ)⁻¹ * tone A r i =
        (f j * (A:ℂ)⁻¹) * (rootZ A ^ (i*r) * conj (rootZ A ^ (j*r))) := by
      rw [← div_eq_mul_inv]
      change f j * conj (tone A r j) * _ * _ = _
      rw [tone_root,tone_root];ring
    simp_rw [e]
    rw [← mul_sum,root_orthogonal hA h (mem_range.mp hj),ite_eq_right (Ne.symm hn),Nat.cast_zero,mul_zero]

def weightPair (A B i j : ℕ) (r : ℕ × ℕ) := tone A r.1 i * tone B r.2 j

theorem invert_two {A B i j : ℕ} (hi : i < A) (hj : j < B) (f g : ℕ → ℂ) :
    (∑ r ∈ range A ×ˢ range B, (fourierAL A f r.1 * fourierAL B g r.2) *
      weightPair A B i j r) = f i * g j := by
  rw [sum_product]
  have eq (x y : ℕ) :
      (fourierAL A f x * fourierAL B g y) * weightPair A B i j (x,y) =
      (fourierAL A f x * tone A x i) * (fourierAL B g y * tone B y j) := by
    unfold weightPair; ring
  simp only [eq, ← mul_sum, ← sum_mul,invert hi,invert hj]

end Niceness.SparseWork
