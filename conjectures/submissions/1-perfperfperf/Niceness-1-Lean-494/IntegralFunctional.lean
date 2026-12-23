import IntegralBound
import Contour
import Words

/-!
# From mask estimates to the inventory indicator

Use all b labels throughout, even at a modified inventory. This avoids a
separate perturbation estimate for the two doubled labels. The polynomial
can be the evaluation of any complex-linear functional on products.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Contour

variable {b : ℕ}

abbrev Word (b : ℕ) := Fin b → Fin b
abbrev Test (b : ℕ) := Discrepancy b (Fin b)

def point (w : Word b) (x : Word b) : ℂ := if w = x then 1 else 0

def indicator (ν : Fin b → ℕ) (w : Word b) : ℂ :=
  if ∀ i, Completion.freq w i = ν i then 1 else 0

theorem evaluate (D : Test b) (f : Word b → ℂ) :
    D f = ∑ w, D (point w) * f w := by
  have he : (∑ w, f w • point w) = f := by
    funext x
    simp [Finset.sum_apply, point]
  calc
    _ = D (∑ w, f w • point w) := by rw [he]
    _ = _ := by simp [map_sum, mul_comm]

theorem product_freq (z : Fin b → ℂ) (w : Word b) :
    wordProduct (fun _ => z) w = ∏ i, z i ^ Completion.freq w i := by
  simp_rw [Joint.freq_sum, ← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]
  simp [wordProduct, apply_ite]

theorem polynomial_eq (D : Test b) (z : Fin b → ℂ) :
    poly univ (fun w => D (point w)) Completion.freq univ z =
    D (wordProduct (fun _ => z)) := by
  rw [evaluate D, poly]
  exact sum_congr rfl fun w _ => by rw [product_freq]

theorem coefficient_eq (D : Test b) (ν : Fin b → ℕ) :
    coefficient univ (fun w => D (point w)) Completion.freq univ ν =
    D (indicator ν) := by
  rw [evaluate D, coefficient]
  apply sum_congr rfl
  intro w _
  unfold indicator
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi.symm)]

/-- The precise finite approximation required of a family of masks. -/
def Approx (Small : (Fin b → ℂ) → Prop) (K r R δ : ℝ) : Prop :=
  ∃ U : Finset (Fin b → ℂ), Family U univ R ∧ log U.card ≤ δ*b ∧
    ∀ z : Fin b → ℂ, (∀ i, ‖z i‖ ≤ K) → ∃ H : ℝ, 0 ≤ H ∧
      (∃ u ∈ U, b * H ≤ ∑ i, (z i * u i).re) ∧
      ∃ v : Fin b → ℂ, (∀ d, ‖v d‖ ≤ min K (H+r)) ∧ Small (normalize (z-v) (2*K))

theorem contour {c ρ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    ∃ K r lam : ℝ, 1 ≤ K ∧ 0 < r ∧ r ≤ 1 ∧ 0 < lam ∧ lam < ρ ∧
      ∀ R : ℝ, 0 ≤ R → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ b ≥ N,
        ∀ (D : Test b) (Small : (Fin b → ℂ) → Prop),
        CommonMask D ρ c → ManySmall D Small lam (100 + log (4*K)) →
        Approx Small K r R δ → ∀ ν : Fin b → ℕ, exceptional univ ν ≤ 4 →
        ‖D (indicator ν)‖ ≤ exp (-(1+c/3)*b) := by
  obtain ⟨K,r,hK,hr,hr1,hparam⟩ := parameters (ε := c/8) (by positivity)
  obtain ⟨lam,hlam,hlam',hcont⟩ := contour_inputs hc hr (hr1.trans hK) hρ
  obtain ⟨M,hM⟩ := coefficient_rate hc hc1 hK
  refine ⟨K,r,lam,hK,hr,hr1,hlam,hlam',?_⟩
  intro R hR
  obtain ⟨l,δ,hl,hδ,N,hN⟩ := hparam R hR
  refine ⟨δ,hδ,max M N,?_⟩
  intro b hb D Small hcommon hmany happrox ν hν
  obtain ⟨U,hfamily,hsize,happ⟩ := happrox
  have hcost := hN b U.card _ (by omega) hsize hν
  have hc' : (r + 2*l*(K+1)^2*R + K⁻¹) * (univ : Finset (Fin b)).card +
      log U.card / l + (1+1/l) * exceptional univ ν ≤ c/8 * (univ : Finset (Fin b)).card := by
    simpa using hcost
  rw [← coefficient_eq]
  refine (bound _ _ _ _ hK hl (exp_pos (-3*c*b/4)).le (exp_pos (-100*b)).le
    hfamily hr.le hR hc' ?_).trans ?_
  · intro z hz
    have hz' : ∀ i, ‖z i‖ ≤ K := fun i => hz i (mem_univ i)
    obtain ⟨H,hH,hu,v,hv,hs⟩ := happ z hz'
    refine ⟨H,hH,by simpa using hu,?_⟩
    rw [polynomial_eq, card_univ, Fintype.card_fin, mul_comm (exp _)]
    exact (hcont b D Small hcommon hmany H hH z v hz' hv hs).1
  · have hfinal := hM b (by omega) 0 (by decide) (Nat.zero_le _)
    simp only [pow_zero, one_mul, Nat.sub_zero] at hfinal
    rw [card_univ, Fintype.card_fin, add_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (exp_pos _).le)).trans hfinal
    linarith [Nat.cast_nonneg (α := ℝ) b]

end Niceness.Audit.Circle
