import UpperBoundary
import UpperWindow

/-! # Weighted arc bounds calibrated to the tolerance of the shift laws -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R P W c p : ℕ} {τ : ℝ}

theorem arc_order (hr : 0 < R) (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128) :
    ∃ H : ℕ, 0 < H ∧ H ≤ R ∧ 32*H*(2*τ) ≤ 1 ∧ 1 ≤ 128*τ*H := by
  have tp := lt_of_lt_of_le (by positivity : (0:ℝ)<1/R) ht
  let H := ⌊1/(64*τ)⌋₊
  have hl : 1/(64*τ) < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : (H:ℝ) ≤ 1/(64*τ) := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity)] at hh
  have h1 : 1 ≤ 128*τ*H := by linarith
  have hp : 0 < H := Nat.cast_pos.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos h1) (by positivity))
  refine ⟨H,hp,?_,by linarith,h1⟩
  rw [div_le_iff₀ (by positivity)] at ht
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ tp
  linarith

theorem Cell.arc (h : Cell R P W c) {x : ℕ → ℝ} (hx : Rim R P W c p x)
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128) {F : ℕ → Prop}
    (hF : ∀ i < W, F i → edgeAD (2*τ) (x i)) :
    ∑ i ∈ (range W).filter F, weight R P c p i ≤ 1536*τ*W := by
  obtain ⟨H,hp,hr,he,hd⟩ := arc_order h.rp ht hu
  have hs : (range W).filter F ⊆ (range W).filter (fun i => edgeAD (2*τ) (x i)) := by
    intro i hi
    obtain ⟨hh,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hh,hF i (mem_range.mp hh) hf⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => weight_pos _ _ _ _ _)).trans
  apply (h.edge_bound hx hp hr he).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) W)]

theorem Cell.cuts (h : Cell R P W c) {w : ℕ → WindowAD}
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128)
    (hF : ∀ z ∈ range R, ∃ x, Rim R P W c p x ∧ ∀ i < W,
      |(w i).slope*z + (w i).offset - x i| ≤ τ) :
    ∑ i ∈ range W, weight R P c p i * ((cutsAD (w i) τ R 0).card:ℝ) ≤
      R * (1536*τ*W) := by
  have he (i : ℕ) : weight R P c p i * ((cutsAD (w i) τ R 0).card:ℝ) =
      ∑ z ∈ range R, if edgeAD τ ((w i).slope * z + (w i).offset) then weight R P c p i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    simp [cutsAD]
  simp_rw [he]
  rw [sum_comm]
  apply le_trans (b := ∑ _z ∈ range R, 1536*τ*W) _ (by simp)
  apply sum_le_sum
  intro z hz
  obtain ⟨x,hx,hd⟩ := hF z hz
  rw [← sum_filter]
  apply h.arc hx ht hu
  intro i hi hf
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,?_⟩
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hd i hi),abs_le.mp hk])

end Niceness.Audit.Upper
