import IntegralU2
import FrequencySum

/-!
# A short average of real character sums

On shifts h the phase is multiplicative except at the h labels which
wrap around the end of the alphabet. This lets us use the bilinear U²
bound for arbitrary real frequencies without truncating a Fourier series.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint
open scoped BigOperators

variable {b : ℕ} [NeZero b]

theorem window_sum (f a c : Fin b → ℂ) (ha : Contour.Bounded a) (hc : Contour.Bounded c)
    {δ : ℝ} (hδ : 0 < δ) (hf : Dual.gowersNorm 2 f ≤ δ) (s : Finset (Fin b)) :
    ‖∑ h ∈ s, ∑ x, c x * (f (x+h) * a h)‖ ≤ δ * b * b := by
  let v := fun h => if h ∈ s then a h else 0
  have hv : Contour.Bounded v := by
    intro h
    unfold v
    split
    · exact ha _
    · simp
  have he := convolution_bound f v c hv hc hδ hf
  have eq (x : Fin b) : c x * (𝔼 h, f (x+h) * v h) =
      (∑ h ∈ s, c x * (f (x+h) * a h)) / (b:ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← mul_div_assoc, mul_sum]
    simp [v, mul_ite]
  simp_rw [eq] at he
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div, norm_div, norm_div,
    Complex.norm_natCast, div_le_iff₀ hb, div_le_iff₀ hb, sum_comm] at he
  exact he

omit [NeZero b] in
theorem wraps (h : Fin b) :
    (univ.filter fun x : Fin b => b ≤ x.val + h.val).card ≤ h.val := by
  let s := univ.filter fun x : Fin b => b ≤ x.val + h.val
  have hs : s.image (fun x => x+h) ⊆ Iio h := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have ht := (mem_filter.mp hx).2
    rw [mem_Iio, Fin.lt_def, Fin.val_add, Nat.mod_eq_sub_mod ht, Nat.mod_eq_of_lt (by omega)]
    omega
  have hp := card_le_card hs
  rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h), Fin.card_Iio] at hp
  exact hp

def phase (x : ℝ) (d : Fin b) := wave (-(x*d.val))

theorem phase_shift {f : Fin b → ℂ} (hf : Contour.Bounded f) (x : ℝ) (h : Fin b) :
    ‖(∑ d, f d * phase x d) - ∑ d, phase x d * (f (d+h) * phase x h)‖ ≤ 2*h.val := by
  rw [← Equiv.sum_comp (Equiv.addRight h) (fun d => f d * phase x d), ← sum_sub_distrib]
  let e := fun d => f (d+h) * phase x (d+h) - phase x d * (f (d+h) * phase x h)
  let s := univ.filter fun d : Fin b => b ≤ d.val + h.val
  have he : ∑ d ∈ s, e d = ∑ d, e d := by
    apply sum_subset (subset_univ _)
    intro d _ hd
    have hlt : d.val + h.val < b := by simpa [s] using hd
    have hm : phase x (d+h) = phase x d * phase x h := by
      unfold phase
      rw [Fin.val_add, Nat.mod_eq_of_lt hlt, Nat.cast_add, ← wave_add]
      congr 1
      ring
    unfold e
    rw [hm]
    ring
  change ‖∑ d, e d‖ ≤ _
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ s, (2:ℝ) := by
      apply sum_le_sum
      intro d _
      apply (norm_sub_le _ _).trans
      simp only [phase, norm_mul, wave_norm, one_mul, mul_one]
      linarith [hf (d+h)]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wraps h)) (by norm_num)

theorem averaged_shift {f : Fin b → ℂ} (hf : Contour.Bounded f) (x : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hu : Dual.gowersNorm 2 f ≤ δ)
    (s : Finset (Fin b)) {R : ℝ} (hs : ∀ h ∈ s, (h.val:ℝ) ≤ R) :
    s.card * ‖∑ d, f d * phase x d‖ ≤ s.card * (2*R) + δ*b*b := by
  let S := ∑ d, f d * phase x d
  let T := fun h => ∑ d, phase x d * (f (d+h) * phase x h)
  have hw : Contour.Bounded (phase (b := b) x) := fun i => by simp [phase]
  have hsum : ‖∑ _h ∈ s, S‖ = s.card * ‖S‖ := by
    rw [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  change s.card * ‖S‖ ≤ _
  rw [← hsum]
  refine (norm_le_norm_sub_add _ (∑ h ∈ s, T h)).trans (add_le_add ?_
    (window_sum f _ _ hw hw hδ hu s))
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ h ∈ s, ‖S-T h‖ ≤ 2*R :=
    fun h hh => (phase_shift hf x h).trans (by linarith [hs h hh])
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hbound

end Niceness.Audit.Circle
