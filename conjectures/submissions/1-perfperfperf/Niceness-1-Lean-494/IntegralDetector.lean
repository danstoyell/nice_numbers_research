import IntegralConclusion

/-!
# Converting a finite family of tests to bounded approximants

We use the smoothed modulus sqrt(L^2 + |x|^2) and its gradient to choose
successive approximants. If each has a detectable residual, adding the
witnessing tests produces a vector whose normalized correlation exceeds
the support function. This proves the required convex approximation
directly without duality or sampling in a convex hull.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real
open scoped ComplexConjugate

def smooth (L : ℝ) (x : ℂ) : ℝ := √(L^2 + ‖x‖^2)
def predict (H L : ℝ) (x : ℂ) : ℂ := (H:ℂ) * conj x / (smooth L x : ℂ)

theorem smooth_sq (L : ℝ) (x : ℂ) : (smooth L x)^2 = L^2 + ‖x‖^2 :=
  sq_sqrt (by positivity)

theorem smooth_ge (L : ℝ) (x : ℂ) : L ≤ smooth L x ∧ ‖x‖ ≤ smooth L x := by
  have h : 0 ≤ smooth L x := by unfold smooth; positivity
  constructor <;> nlinarith [smooth_sq L x, sq_nonneg L, sq_nonneg ‖x‖]

theorem predict_norm {H L : ℝ} (hH : 0 ≤ H) (hL : 0 < L) (x : ℂ) :
    ‖predict H L x‖ ≤ H := by
  have hx := smooth_ge L x
  have hp := hL.trans_le hx.1
  rw [predict, norm_div, norm_mul, Complex.norm_of_nonneg hH, RCLike.norm_conj,
    Complex.norm_of_nonneg hp.le, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left hx.2 hH

theorem predict_step {H L θ : ℝ} (hH : 0 ≤ H) (hL : 0 < L) (hθ : 0 < θ)
    (hcost : H ≤ θ * L) (x : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    H * smooth L (x+u) ≤ H * smooth L x + (predict H L x * u).re + θ/2 := by
  have hx := hL.trans_le (smooth_ge L x).1
  have heq : ‖x+u‖^2 = ‖x‖^2 + ‖u‖^2 + 2*(conj x * u).re := by
    rw [add_comm x u, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, mul_comm (conj x), add_comm (‖u‖^2)]
  have h : 2*smooth L x*(smooth L (x+u)-smooth L x) ≤ 1 + 2*(conj x * u).re := by
    nlinarith [sq_nonneg (smooth L (x+u)-smooth L x), smooth_sq L (x+u), smooth_sq L x,
      norm_nonneg u]
  have ha := mul_le_mul_of_nonneg_left h hH
  have hb := hcost.trans (mul_le_mul_of_nonneg_left (smooth_ge L x).1 hθ.le)
  rw [predict, div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply (mul_le_mul_iff_left₀ hx).mp
  rw [add_mul, add_mul, div_mul_cancel₀ _ hx.ne']
  linarith

variable {b : ℕ}

def Detector (A : Finset (Fin b → ℂ)) (Small : (Fin b → ℂ) → Prop) (K θ : ℝ) : Prop :=
  ∀ z v : Fin b → ℂ, (∀ i, ‖z i‖ ≤ K) → (∀ i, ‖v i‖ ≤ K) →
    ¬ Small (Contour.normalize (z-v) (2*K)) →
      ∃ u ∈ A, b * θ ≤ ∑ i, ((z i - v i) * u i).re

def path {A : Finset (Fin b → ℂ)} {n : ℕ} (f : Fin n → ↥A) (i : Fin b) : ℂ :=
  ∑ j, (f j).val i

theorem path_norm {A : Finset (Fin b → ℂ)} (hbnd : ∀ u ∈ A, Contour.Bounded u)
    {n : ℕ} (f : Fin n → ↥A) (i : Fin b) : ‖path f i‖ ≤ n := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := univ) (fun j _ => hbnd _ (f j).property i)

theorem path_gain {A : Finset (Fin b → ℂ)} (hbnd : ∀ u ∈ A, Contour.Bounded u)
    {K H θ L : ℝ} {Small : (Fin b → ℂ) → Prop} (hdet : Detector A Small K θ)
    (hθ : 0 < θ) (hL : 0 < L) (hH : 0 ≤ H) (hHK : H ≤ K) (hc : H ≤ θ*L)
    {z : Fin b → ℂ} (hz : ∀ i, ‖z i‖ ≤ K)
    (hbad : ∀ v : Fin b → ℂ, (∀ i, ‖v i‖ ≤ H) → ¬ Small (Contour.normalize (z-v) (2*K)))
    (n : ℕ) :
    ∃ f : Fin n → ↥A,
      H * ∑ i, smooth L (path f i) + b * (n : ℝ) * θ/2 ≤
        (∑ i, (z i * path f i).re) + b * (H * L) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [path, smooth, sqrt_sq hL.le, mul_comm, mul_assoc]
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    let v := fun i => predict H L (path f i)
    have hv : ∀ i, ‖v i‖ ≤ H := fun i => predict_norm hH hL _
    obtain ⟨u,hu,hcorr⟩ := hdet z v hz (fun i => (hv i).trans hHK) (hbad v hv)
    let g : Fin (n+1) → ↥A := Fin.cons ⟨u,hu⟩ f
    have hg (i : Fin b) : path g i = path f i + u i := by
      rw [path, Fin.sum_univ_succ]
      simp [g, path, add_comm]
    have ht := sum_le_sum (s := univ) fun i _ =>
      predict_step hH hL hθ hc (path f i) (hbnd _ hu i)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at ht
    simp only [sub_mul, Complex.sub_re, sum_sub_distrib, v] at hcorr
    refine ⟨g, ?_⟩
    simp only [hg, mul_add (z _), Complex.add_re, sum_add_distrib, Nat.cast_succ]
    linarith

end Niceness.Audit.Circle
