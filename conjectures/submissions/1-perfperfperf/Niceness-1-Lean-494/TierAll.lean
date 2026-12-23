import TierSum
noncomputable section
namespace Niceness.SparseWork
open Finset Real
open scoped Classical

theorem small_full {A Z : ℕ} (h : A ≤ Z) : smallAL A Z = range A := by
  apply filter_true_of_mem
  intro x hx
  have h1 : x < A := mem_range.mp hx
  intro h2
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
  have h3 := h2 1 (by decide) (by simpa using hz) 0
  simp at h3
  omega

namespace Rows
variable {b Q : ℕ} {u v : Rows b Q depth} {T : ℕ × ℕ → ℂ} {R : ℝ}

theorem summed (hb : 2 ≤ b) (hbase : exp (100000000*b) ≤ (Q:ℝ))
    (hR : 0 ≤ R) (hs : Saving u v T R) (ht : ∀ r, ‖T r‖ ≤ R)
    (hu : u.err ≤ 1/(Q:ℝ)^28) (hv : v.err ≤ 1/(Q:ℝ)^28)
    (hf : u.size ≤ b^b) (hg : v.size ≤ b^b) :
    ‖∑ r ∈ range u.size ×ˢ range v.size, u.delta v r * T r‖ ≤ exp (-101*b)*R := by
  have hq : 0 < Q := by exact_mod_cast (show (0:ℝ) < Q from (exp_pos _).trans_le hbase)
  have hw := tiers hb hbase hR hs ht hu hv b
  have hle : b^b ≤ Q*b^b := Nat.le_mul_of_pos_left _ hq
  rw [box,small_full (hf.trans hle),small_full (hg.trans hle)] at hw
  apply ((norm_sum_le _ _).trans hw).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hR
  apply (mul_le_mul_of_nonneg_right (add_one_le_exp (b:ℝ)) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith [Nat.cast_nonneg (α := ℝ) b]

end Rows
end Niceness.SparseWork
