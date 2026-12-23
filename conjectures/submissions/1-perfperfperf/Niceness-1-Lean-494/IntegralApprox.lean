import IntegralDetector

/-!
# A finite net of dual tests suffices for the contour approximation
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real

variable {b : ℕ}

def scale (u : Fin b → ℂ) : ℝ := max 1 ((∑ i, ‖u i‖) / b)
def cap (u : Fin b → ℂ) : Fin b → ℂ := fun i => u i / (scale u : ℂ)

theorem scale_pos (u : Fin b → ℂ) : 0 < scale u := zero_lt_one.trans_le (le_max_left _ _)

theorem cap_norm (u : Fin b → ℂ) (i : Fin b) : ‖cap u i‖ ≤ ‖u i‖ := by
  rw [cap, norm_div, Complex.norm_of_nonneg (scale_pos _).le]
  exact div_le_self (norm_nonneg _) (le_max_left _ _)

theorem cap_sum (hb : 0 < b) (u : Fin b → ℂ) : ∑ i, ‖cap u i‖ ≤ b := by
  have hb' : 0 < (b:ℝ) := by positivity
  simp only [cap, norm_div, Complex.norm_of_nonneg (scale_pos _).le, ← sum_div]
  rw [div_le_iff₀ (scale_pos _), mul_comm, ← div_le_iff₀ hb']
  exact le_max_right _ _

theorem cap_pair (z u : Fin b → ℂ) :
    ∑ i, (z i * cap u i).re = (∑ i, (z i * u i).re) / scale u := by
  simp only [cap, ← mul_div_assoc, Complex.div_ofReal_re, sum_div]

open Classical in
def candidates (A : Finset (Fin b → ℂ)) (T : ℕ) : Finset (Fin b → ℂ) :=
  univ.image (fun f : Fin T → ↥A => cap (path f))

variable {A : Finset (Fin b → ℂ)}

theorem candidates_family (hb : 0 < b) (h0 : 0 ∈ A)
    (ha : ∀ u ∈ A, Contour.Bounded u) (T : ℕ) :
    Family (candidates A T) univ ((T:ℝ)^2) := by
  classical
  constructor
  · refine mem_image.mpr ⟨fun _ => ⟨0,h0⟩, mem_univ _, ?_⟩
    ext i
    simp [path, cap]
  · intro u hu
    obtain ⟨f,_,rfl⟩ := mem_image.mp hu
    simpa using cap_sum hb (path f)
  · intro u hu
    obtain ⟨f,_,rfl⟩ := mem_image.mp hu
    apply (sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((cap_norm (path f) i).trans (path_norm ha f i)) 2)).trans_eq
    simp [mul_comm]

theorem candidates_size (h0 : 0 ∈ A) (T : ℕ) :
    log (candidates A T).card ≤ T * log A.card := by
  classical
  have h : (candidates A T).card ≤ A.card^T := by
    unfold candidates
    apply card_image_le.trans_eq
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hp : 0 < ((candidates A T).card : ℝ) := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨_,mem_image.mpr ⟨fun _ => ⟨0,h0⟩, mem_univ _, rfl⟩⟩
  have h' : ((candidates A T).card : ℝ) ≤ (A.card : ℝ)^T := by exact_mod_cast h
  simpa only [log_pow] using log_le_log hp h'

theorem pair_bound {K : ℝ} {z : Fin b → ℂ} (hz : ∀ i, ‖z i‖ ≤ K) (u : Fin b → ℂ) :
    ∑ i, (z i * u i).re ≤ K * ∑ i, ‖u i‖ := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hz i) (norm_nonneg _)

theorem detector_approx {K r θ δ : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (hθ : 0 < θ)
    (hb : 0 < b) (h0 : 0 ∈ A) (ha : ∀ u ∈ A, Contour.Bounded u)
    {Small : (Fin b → ℂ) → Prop} (hd : Detector A Small K θ)
    {T : ℕ} (hT : K*(K/θ+1) < T*θ/2) (hsize : T * log A.card ≤ δ*b) :
    Approx Small K r ((T:ℝ)^2) δ := by
  let U := candidates A T
  have hf := candidates_family hb h0 ha T
  refine ⟨U,hf,(candidates_size h0 T).trans hsize,?_⟩
  intro z hz
  let pair := fun u : Fin b → ℂ => ∑ i, (z i * u i).re
  obtain ⟨u,hu,hmax⟩ := U.exists_max_image pair ⟨0,hf.zero⟩
  let H := pair u / b
  have hb' : 0 < (b : ℝ) := by positivity
  have hH : 0 ≤ H := div_nonneg (by simpa [pair] using hmax _ hf.zero) hb'.le
  have hHK : H ≤ K := by
    apply (div_le_iff₀ hb').mpr
    exact (pair_bound hz u).trans (mul_le_mul_of_nonneg_left (by simpa using hf.first u hu) hK.le)
  have hpair : pair u = b * H := by rw [mul_comm]; exact (div_mul_cancel₀ _ hb'.ne').symm
  refine ⟨H,hH,⟨u,hu,hpair.ge⟩,?_⟩
  by_contra hbad
  push Not at hbad
  let L := K/θ
  have hL : 0 < L := by unfold L; positivity
  have hc : H ≤ θ*L := by unfold L; rw [mul_div_cancel₀ _ hθ.ne']; exact hHK
  obtain ⟨f,hf'⟩ := path_gain ha hd hθ hL hH hHK hc hz
      (fun v hv => hbad v fun i => le_min ((hv i).trans hHK) ((hv i).trans (by linarith))) T
  have hsum : ∑ i, ‖path f i‖ ≤ ∑ i, smooth L (path f i) :=
    sum_le_sum (fun i _ => (smooth_ge L (path f i)).2)
  have hmain : H * ∑ i, ‖path f i‖ + K * b < pair (path f) := by
    have hs := mul_le_mul_of_nonneg_left hsum hH
    have hl : b * (H * L) ≤ b * (K * (K/θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHK hL.le) hb'.le
    unfold pair
    linarith [mul_lt_mul_of_pos_left hT hb']
  have hlarge : (b:ℝ) ≤ ∑ i, ‖path f i‖ := by
    apply (mul_le_mul_iff_right₀ hK).mp
    unfold pair at hmain
    linarith [pair_bound hz (path f), show 0 ≤ H * ∑ i, ‖path f i‖ by positivity]
  have hmem : cap (path f) ∈ U := mem_image.mpr ⟨f,mem_univ _,rfl⟩
  have hcap := (hmax _ hmem).trans_eq hpair
  unfold pair at hcap hmain
  rw [cap_pair, div_le_iff₀ (scale_pos _), scale, max_eq_right ((one_le_div hb').mpr hlarge),
    ← mul_div_assoc, mul_comm (b:ℝ) H, mul_assoc H, mul_div_assoc H, mul_div_cancel_left₀ _ hb'.ne'] at hcap
  linarith [mul_nonneg hK.le hb'.le]

end Niceness.Audit.Circle
