import PermReplace

/-!
# Fixed-length projected sums with designated exterior masks
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Joint Joint.Perm
open scoped ComplexConjugate

variable {p : Params} {b n s ℓ : ℕ} {R : ℝ} {f : Masks b}

theorem adjoint_bounded (hf : ∀ i, Contour.Bounded (f i)) (i : Fin b) :
    Contour.Bounded (adjointMasks f i) := by
  intro d
  rw [adjointMasks,Complex.norm_conj]
  exact hf _ _

theorem adjoint_band (s : ℕ) (f : Masks b) :
    bandSum b s (adjointMasks f) = conj (bandSum b s f) := by
  simp only [bandSum,map_sum,Contour.wordProduct,map_prod,adjointMasks]

theorem exterior_shifted (hl : Valid b n) (hr : Room p b n)
    (hn : len b (n^2) = s) (hroom : ∀ n ∈ A b, Room p b n)
    (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    (hu : ∀ i, Contour.Bounded (f i)) (hp : 0 ≤ R)
    (h : ∀ r, ‖bandSum b s (replaceMasks hl hr f r)‖ ≤ R) :
    ‖∑ n ∈ band b s, shiftedProjection p b n f‖ ≤ 4*R := by
  rw [band_expansion hb hl hr hn hroom]
  have mass := absolute_four_blocks hf hb hℓ h₂ h₃
    (U := innerMasks hl hr f) (fun i => hu _)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right mass hp)
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)

theorem exterior_bound (hl : Valid b n) (hr : Room p b n)
    (hn : len b (n^2) = s) (hroom : ∀ n ∈ A b, Room p b n)
    (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    (hu : ∀ i, Contour.Bounded (f i)) (hp : 0 ≤ R)
    (h : ∀ g : Masks b, (∀ i, Contour.Bounded (g i)) →
      (∀ i ∉ slots (address hl hr), g i = f i) → ‖bandSum b s g‖ ≤ R) :
    ‖∑ n ∈ band b s, projectedProduct p b n f‖ ≤ 4*R := by
  have hA := exterior_shifted hl hr hn hroom hf hb hℓ h₂ h₃ hu hp (fun r =>
    h _ (replace_bounded hl hr hu r) (fun _ hi => replace_out _ _ _ _ hi))
  have hB := exterior_shifted hl hr hn hroom hf hb hℓ h₂ h₃ (adjoint_bounded hu) hp (by
    intro r
    let g := replaceMasks hl hr (adjointMasks f) r
    have a := h (adjointMasks g)
      (adjoint_bounded (replace_bounded hl hr (adjoint_bounded hu) r)) (by
        intro i hi
        funext d
        unfold adjointMasks g
        rw [replace_out hl hr _ _ hi]
        simp [adjointMasks])
    rw [adjoint_band, Complex.norm_conj] at a
    exact a)
  have eq : 2 * (∑ n ∈ band b s, projectedProduct p b n f) =
      (∑ n ∈ band b s, shiftedProjection p b n f) +
        conj (∑ n ∈ band b s, shiftedProjection p b n (adjointMasks f)) := by
    rw [mul_sum, map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => projection_split p b k f
  have key := norm_add_le (∑ n ∈ band b s, shiftedProjection p b n f)
    (conj (∑ n ∈ band b s, shiftedProjection p b n (adjointMasks f)))
  rw [← eq,norm_mul,Complex.norm_ofNat,Complex.norm_conj] at key
  linarith

end Niceness.Audit.Circle
