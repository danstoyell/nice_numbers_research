import IntegralEntropy
import IntegralApprox

/-!
# Subexponential covering of every fixed collection of dual functions
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real

theorem dual_cover (t : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      ∃ A : Finset (Fin b → ℂ), Cover A t δ ∧ log A.card ≤ ε*b := by
  let η := δ / (2 * (2:ℝ)^t)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨Q,hQ,hq⟩ := disc_net hη
  obtain ⟨q,hq0,_⟩ := hq 0 (by simp)
  have hQ' : Q.Nonempty := ⟨q,hq0⟩
  obtain ⟨k,hk⟩ := block_size Q.card (card_pos.mpr hQ')
    (show 0 < ε/2/(2:ℝ)^t by positivity)
  let D := (2:ℕ)^k
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*D*(D:ℝ)^(2^t))^2/η^2)
  obtain ⟨L,hL⟩ := exists_nat_gt (log (t+2:ℝ)/(ε/2))
  refine ⟨D+M+L,?_⟩
  intro b hb hn inst
  obtain ⟨n,_,_,hpow⟩ := hb
  have hkn : k ≤ n := by
    have h : (2:ℕ)^k ≤ 2^n := by rw [← hpow]; exact show D ≤ b by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  let B := (2:ℕ)^(n-k)
  have hlen : B * D = b := by
    unfold B D
    rw [← pow_add, Nat.sub_add_cancel hkn, hpow]
  let E : Fin B × Fin D ≃ Fin b := Fintype.equivOfCardEq (by simp [hlen])
  let : NeZero D := ⟨hD.ne'⟩
  have hsize : (2*D*(D:ℝ)^(2^t))^2 ≤ (b:ℝ) * η^2 := by
    have h : (M:ℝ) ≤ b := by exact_mod_cast (show M ≤ b by omega)
    exact (div_le_iff₀ (by positivity : 0 < η^2)).mp (hM.le.trans h)
  have hsmall : log (t+2:ℝ) ≤ ε/2 * b := by
    have h : (L:ℝ) ≤ b := by exact_mod_cast (show L ≤ b by omega)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp (hL.le.trans h)
  have he : 2 * (2:ℝ)^t * η = δ := by unfold η; exact mul_div_cancel₀ _ (by positivity)
  refine ⟨allNet E Q t, ?_, ?_⟩
  · simpa only [he] using allNet_cover E hQ hη hq t (by simpa using hsize)
  · simpa using allNet_entropy E hQ' t (δ := ε) (by simpa using hsmall)
      (by simpa [D] using hk)

def Uniform {b : ℕ} [NeZero b] (t : ℕ) (δ : ℝ) (f : Fin b → ℂ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ t → Dual.gowersNorm j f ≤ δ

variable {b : ℕ} [NeZero b]

def cutoff (t : ℕ) (δ : ℝ) := (min δ 1) ^ (2^t)

theorem detection {t : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A : Finset (Fin b → ℂ)} (ha : Cover A t (cutoff t δ/2))
    {f : Fin b → ℂ} (hf : Energy.Bounded f) (hbad : ¬ Uniform t δ f) :
    ∃ u ∈ A, b * (cutoff t δ/2) ≤ ∑ i, (f i * u i).re := by
  unfold Uniform at hbad
  push Not at hbad
  obtain ⟨j,hj,hjt,hfail⟩ := hbad
  have hpow : cutoff t δ ≤ Dual.cubePower j f := by
    rw [← Dual.gowersNorm_pow (by omega : 0 < j)]
    apply (pow_le_pow_of_le_one (by positivity : 0 ≤ min δ 1) (min_le_right _ _)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hjt)).trans
    exact pow_le_pow_left₀ (by positivity) ((min_le_left _ _).trans hfail.le) _
  obtain ⟨u,hu,hgap⟩ := ha.covers j hjt f hf
  rw [Fintype.card_fin] at hgap
  rw [Dual.cubePower, Dual.dual_identity, Complex.re_expect, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos b))] at hpow
  have he (i : Fin b) :
      (f i * Dual.dual j f i).re - (f i * u i).re ≤ ‖Dual.dual j f i - u i‖ := by
    rw [← Complex.sub_re, ← mul_sub]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf i)
  have hsum := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_sub_distrib] at hsum
  exact ⟨u,hu,by linarith⟩

theorem cover_detector {t : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    {A : Finset (Fin b → ℂ)} (ha : Cover A t (cutoff t δ/2)) :
    Detector A (Uniform t δ) K (K * cutoff t δ) := by
  intro z v hz hv hbad
  have hf : Energy.Bounded (Contour.normalize (z-v) (2*K)) := by
    apply Contour.bounded_normalize (by positivity)
    intro i
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [hz i,hv i])
  obtain ⟨u,hu,hcorr⟩ := detection hδ ha hf hbad
  simp only [Contour.normalize, Pi.sub_apply, div_mul_eq_mul_div, Complex.div_ofReal_re,
    ← sum_div] at hcorr
  rw [le_div_iff₀ (by positivity : 0 < 2*K)] at hcorr
  exact ⟨u,hu,by linarith⟩

end Niceness.Audit.Circle
