import TierPrice
noncomputable section
namespace Niceness.SparseWork.Rows
open Finset Real
open scoped Classical
variable {b Q X Y : ℕ} {u v : Rows b Q depth} {T : ℕ × ℕ → ℂ} {R : ℝ}

def Saving (u v : Rows b Q depth) (T : ℕ × ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ X : ℕ, Q ≤ X → ∀ r : ℕ × ℕ, r.1 < u.size → r.2 < v.size →
    high u.size r.1 X ∨ high v.size r.2 X →
    ‖T r‖ ≤ R / (X:ℝ)^(1/10000:ℝ)

theorem one_tier (hb : 2 ≤ b) (hbase : exp (100000000*b) ≤ (Q:ℝ))
    (hR : 0 ≤ R) (hs : Saving u v T R) (hx : Q ≤ X) (hy : 0 < Y) (hxy : Y ≤ X*b) :
    (∑ r ∈ u.box v Y \ u.box v X, ‖u.delta v r * T r‖) ≤ exp (-108*b) * R := by
  have hp := hbase.trans (by exact_mod_cast hx : (Q:ℝ) ≤ X)
  have hp' : (0:ℝ) < X := (exp_pos _).trans_le hp
  let d := (X:ℝ)^(1/10000:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hpoint (r : ℕ × ℕ) (h : r ∈ u.box v Y \ u.box v X) :
      ‖u.delta v r * T r‖ ≤ ‖u.delta v r‖ * (R/d) := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨h3,h4⟩ := mem_product.mp h1
    have h5 := (mem_filter.mp h3).1
    have h6 := (mem_filter.mp h4).1
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply hs X hx r (mem_range.mp h5) (mem_range.mp h6)
    by_contra! hne
    exact h2 (mem_product.mpr ⟨mem_filter.mpr ⟨h5,hne.1⟩, mem_filter.mpr ⟨h6,hne.2⟩⟩)
  apply (sum_le_sum hpoint).trans
  rw [← sum_mul]
  have hc : (∑ r ∈ u.box v Y \ u.box v X, ‖u.delta v r‖) ≤ exp (-108*b)*d :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => norm_nonneg _)).trans
      ((u.high_mass v hy).trans (tier_price hb hp hy hxy))
  apply (mul_le_mul_of_nonneg_right hc (div_nonneg hR hd.le)).trans
  exact le_of_eq (by field_simp)

theorem tiers (hb : 2 ≤ b) (hbase : exp (100000000*b) ≤ (Q:ℝ))
    (hR : 0 ≤ R) (hs : Saving u v T R) (ht : ∀ r, ‖T r‖ ≤ R)
    (hu : u.err ≤ 1/(Q:ℝ)^28) (hv : v.err ≤ 1/(Q:ℝ)^28) (j : ℕ) :
    (∑ r ∈ u.box v (Q*b^j), ‖u.delta v r * T r‖) ≤ ((j:ℝ)+1) * (exp (-108*b)*R) := by
  have hq : 0 < Q := by exact_mod_cast (show (0:ℝ) < Q from (exp_pos _).trans_le hbase)
  induction j with
  | zero =>
    rw [pow_zero,mul_one,Nat.cast_zero,zero_add,one_mul]
    simp only [norm_mul]
    apply (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _))).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((u.low_mass v hq).trans (tier_bottom hb hbase hu hv)) hR
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    have hX : Q ≤ Q*b^j := Nat.le_mul_of_pos_right _ (by positivity)
    have hsub := u.box_mono v (Nat.le_mul_of_pos_right (Q*b^j) (by omega : 0 < b))
    rw [← sum_sdiff hsub,Nat.cast_succ]
    have h := one_tier hb hbase hR hs hX (by positivity) (le_refl _)
    linarith

end Niceness.SparseWork.Rows
