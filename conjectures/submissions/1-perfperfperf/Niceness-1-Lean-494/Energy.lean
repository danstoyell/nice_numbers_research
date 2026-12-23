import NicenessConjectures.Lemmas

/-!
# The bounded approximation iteration of Section 7

The real inner product on ℂ is the real part of the complex pairing.
The same proof works for values in any real inner product space. The
polynomial for clipping depends on the desired correlation and can be
chosen before the finite digit group or the input function is given.
-/

namespace Niceness.Audit.Energy

open scoped InnerProductSpace
open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The correlation step before projection. -/
theorem greedy_decrement {v w ψ : E} {c : ℝ} (hc : 0 < c) (hψ : ‖ψ‖ ≤ 1)
    (hcor : c ≤ ⟪v - w, ψ⟫_ℝ) :
    ‖v - (w + c • ψ)‖ ^ 2 ≤ ‖v - w‖ ^ 2 - c ^ 2 := by
  have hs : ‖c • ψ‖ ≤ c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le hψ
  rw [sub_add_eq_sub_sub, norm_sub_sq_real (v - w), real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left hcor hc.le, norm_nonneg (c • ψ)]

/-- Radial projection onto the closed unit ball. -/
def clip (y : E) : E := (max 1 ‖y‖)⁻¹ • y

theorem clip_norm (y : E) : ‖clip y‖ ≤ 1 := by
  have hp : 0 < max 1 ‖y‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_le_iff₀ hp).mpr (by simp)

theorem clip_nearer {v : E} (hv : ‖v‖ ≤ 1) (y : E) :
    ‖v - clip y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by
  rcases le_total ‖y‖ 1 with hy | hy
  · simp [clip, max_eq_left hy]
  have hp : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have hnorm : ‖clip y‖ = 1 := by
    rw [clip, max_eq_right hy, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hid : ‖y‖ • clip y = y := by
    rw [clip, max_eq_right hy, smul_inv_smul₀ hp.ne']
  have hi : ⟪v, clip y⟫_ℝ ≤ 1 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm v (clip y))
    rw [hnorm, mul_one] at h
    exact h.trans hv
  have he : ⟪v, y⟫_ℝ = ‖y‖ * ⟪v, clip y⟫_ℝ := by
    rw [← real_inner_smul_right, hid]
  rw [norm_sub_sq_real, norm_sub_sq_real, he, hnorm]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hi), sq_nonneg (‖y‖ - 1)]

/-- For complex input this is a polynomial in the input and its conjugate,
since the squared norm is their product. -/
def radial (p : Polynomial ℝ) (y : E) : E := p.eval (‖y‖ ^ 2) • y

def Fits (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Polynomial ℝ) (c : ℝ) : Prop :=
  ∀ y : E, ‖y‖ ≤ 2 → ‖radial p y‖ ≤ 1 ∧ ‖radial p y - clip y‖ ≤ c ^ 2 / 32

/-- Approximate the scalar radial multiplier on [0,4], then rescale once
so that the entire polynomial image of the radius-two ball is one-bounded. -/
theorem exists_fitting_polynomial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) : ∃ p : Polynomial ℝ, Fits E p c := by
  let ε := c ^ 2 / 32
  have hε : 0 < ε := by unfold ε; positivity
  let f := fun t : ℝ => (max 1 (Real.sqrt t))⁻¹
  have hf : Continuous f := by
    apply (continuous_const.max Real.continuous_sqrt).inv₀
    intro t
    exact (zero_lt_one.trans_le (le_max_left 1 (Real.sqrt t))).ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 4 f hf.continuousOn
    (ε / 4) (by positivity)
  let M := 1 + ε / 2
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M⁻¹ • p, ?_⟩
  intro y hy
  let z := radial p y
  have hz : ‖z - clip y‖ ≤ ε / 2 := by
    have h := hp (‖y‖ ^ 2) ⟨sq_nonneg _, by nlinarith [norm_nonneg y]⟩
    simp only [f, Real.sqrt_sq (norm_nonneg y)] at h
    unfold z radial clip
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul h.le hy (norm_nonneg _) (by positivity)).trans (by linarith)
  have hzM : ‖z‖ ≤ M := by
    unfold M
    linarith [norm_sub_norm_le z (clip y), clip_norm y]
  have hu : ‖M⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
    exact (inv_mul_le_iff₀ hM).mpr (by simpa using hzM)
  have hs : ‖M⁻¹ • z - z‖ ≤ ε / 2 := by
    have he : M⁻¹ • z - z = (1 - M) • (M⁻¹ • z) := by
      rw [sub_smul, one_smul, smul_inv_smul₀ hM.ne']
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by unfold M; linarith)]
    exact (mul_le_of_le_one_right (by unfold M; linarith) hu).trans (by unfold M; linarith)
  have hid : radial (M⁻¹ • p) y = M⁻¹ • z := by
    rw [radial, Polynomial.eval_smul, smul_eq_mul, ← smul_smul]
    rfl
  rw [hid]
  refine ⟨hu, ?_⟩
  change ‖M⁻¹ • z - clip y‖ ≤ ε
  have ht := norm_add_le (M⁻¹ • z - z) (z - clip y)
  rw [sub_add_sub_cancel] at ht
  linarith

/-- Pointwise control of the squared error. Correlations need only
be positive after summing over all coordinates. -/
theorem radial_step {p : Polynomial ℝ} {c : ℝ} (hp : Fits E p c)
    (hc : 0 < c) (hc1 : c ≤ 1) {v w ψ : E}
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1) :
    ‖radial p (w + c • ψ)‖ ≤ 1 ∧
    ‖v - radial p (w + c • ψ)‖ ^ 2 ≤
      ‖v - w‖ ^ 2 - 2 * c * ⟪v - w, ψ⟫_ℝ + (c ^ 2 + c ^ 2 / 8) := by
  let y := w + c • ψ
  have hs : ‖c • ψ‖ ≤ c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le hψ
  have hy : ‖y‖ ≤ 2 := by
    unfold y
    linarith [norm_add_le w (c • ψ)]
  obtain ⟨hu, hdist⟩ := hp y hy
  refine ⟨hu, ?_⟩
  let r := ‖v - radial p y‖
  let s := ‖v - clip y‖
  have hrs : r - s ≤ c ^ 2 / 32 := by
    have h := norm_sub_norm_le (v - radial p y) (v - clip y)
    rw [sub_sub_sub_cancel_left, norm_sub_rev (clip y) (radial p y)] at h
    exact h.trans hdist
  have hsum : r + s ≤ 4 := by
    unfold r s
    linarith [norm_sub_le v (radial p y), norm_sub_le v (clip y), clip_norm y]
  have hsum0 : 0 ≤ r + s := by unfold r s; positivity
  have hextra : r ^ 2 ≤ s ^ 2 + c ^ 2 / 8 := by
    nlinarith [mul_le_mul hrs hsum hsum0 (by positivity)]
  have hraw : ‖v - y‖ ^ 2 ≤ ‖v - w‖ ^ 2 - 2 * c * ⟪v - w, ψ⟫_ℝ + c ^ 2 := by
    unfold y
    rw [sub_add_eq_sub_sub, norm_sub_sq_real (v - w), real_inner_smul_right]
    nlinarith [norm_nonneg (c • ψ)]
  have hclip : s ^ 2 ≤ ‖v - y‖ ^ 2 := clip_nearer hv y
  change r ^ 2 ≤ _
  linarith

variable {ι : Type*}

/-- One fixed polynomial is applied after every atom update. -/
def update (p : Polynomial ℝ) (c : ℝ) (w ψ : ι → E) : ι → E :=
  fun i => radial p (w i + c • ψ i)

def Bounded (w : ι → E) : Prop := ∀ i, ‖w i‖ ≤ 1

variable [Fintype ι]

/-- Total squared error. Using the total instead of the mean avoids any
normalization convention for finite inner product spaces. -/
def error (v w : ι → E) : ℝ := ∑ i, ‖v i - w i‖ ^ 2

def Correlates (c : ℝ) (v w ψ : ι → E) : Prop :=
  Fintype.card ι * c ≤ ∑ i, ⟪v i - w i, ψ i⟫_ℝ

/-- After clipping, a positive average correlation still gives the claimed
mean square decrease of at least c²/2. -/
theorem update_decrement {p : Polynomial ℝ} {c : ℝ} (hp : Fits E p c)
    (hc : 0 < c) (hc1 : c ≤ 1) {v w ψ : ι → E}
    (hv : Bounded v) (hw : Bounded w) (hψ : Bounded ψ) (hcor : Correlates c v w ψ) :
    Bounded (update p c w ψ) ∧
      error v (update p c w ψ) ≤ error v w - Fintype.card ι * (c ^ 2 / 2) := by
  have hstep := fun i => radial_step hp hc hc1 (hv i) (hw i) (hψ i)
  refine ⟨fun i => (hstep i).1, ?_⟩
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => (hstep i).2)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  unfold Correlates at hcor
  unfold error update
  have hrem : 0 ≤ (Fintype.card ι : ℝ) * c ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hcor hc.le]

/-- A certificate of the precise number of legal greedy steps. The atoms
may depend on all preceding choices. -/
inductive Iteration (p : Polynomial ℝ) (c : ℝ) (v : ι → E)
    (atoms : Set (ι → E)) (good : (ι → E) → Prop) : ℕ → (ι → E) → Prop where
  | start : Iteration p c v atoms good 0 0
  | step {n : ℕ} {w ψ : ι → E} :
      Iteration p c v atoms good n w → ¬ good w →
      ψ ∈ atoms → Bounded ψ → Correlates c v w ψ →
      Iteration p c v atoms good (n + 1) (update p c w ψ)

theorem iteration_bound {p : Polynomial ℝ} {c : ℝ} (hp : Fits E p c)
    (hc : 0 < c) (hc1 : c ≤ 1) {v w : ι → E} (hv : Bounded v)
    {atoms : Set (ι → E)} {good : (ι → E) → Prop} {n : ℕ}
    (it : Iteration p c v atoms good n w) :
    Bounded w ∧ error v w + n * ((Fintype.card ι : ℝ) * (c ^ 2 / 2)) ≤ Fintype.card ι := by
  induction it with
  | start =>
    refine ⟨fun _ => by simp, ?_⟩
    have hs : ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) :=
      sum_le_sum fun i _ => by nlinarith [hv i, norm_nonneg (v i)]
    simpa [error] using hs
  | step _ _ _ hψ hcor ih =>
    obtain ⟨hb, hd⟩ := update_decrement hp hc hc1 hv ih.1 hψ hcor
    refine ⟨hb, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith [ih.2]

/-- If each failing state admits a bounded correlating atom, some greedy
iteration reaches a good, bounded approximant in at most ⌈2/c²⌉ steps.
This bound does not depend on the size of the index set or on the atoms. -/
theorem terminal [Nonempty ι] {p : Polynomial ℝ} {c : ℝ} (hp : Fits E p c)
    (hc : 0 < c) (hc1 : c ≤ 1) {v : ι → E} (hv : Bounded v)
    {atoms : Set (ι → E)} {good : (ι → E) → Prop}
    (horacle : ∀ w, Bounded w → ¬ good w →
        ∃ ψ ∈ atoms, Bounded ψ ∧ Correlates c v w ψ) :
    ∃ n ≤ ⌈2 / c ^ 2⌉₊, ∃ w, Iteration p c v atoms good n w ∧ Bounded w ∧ good w := by
  by_contra hfail
  let N := ⌈2 / c ^ 2⌉₊
  have hpath : ∀ n ≤ N + 1, ∃ w, Iteration p c v atoms good n w := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, .start⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, it⟩ := ih (by omega)
      have hb := (iteration_bound hp hc hc1 hv it).1
      have hbad : ¬ good w := fun h => hfail ⟨n, Nat.le_of_succ_le_succ hn, w, it, hb, h⟩
      obtain ⟨ψ, ha, hψ, hcor⟩ := horacle w hb hbad
      exact ⟨_, .step it hbad ha hψ hcor⟩
  obtain ⟨w, it⟩ := hpath (N + 1) le_rfl
  have hbound := (iteration_bound hp hc hc1 hv it).2
  have hzero : 0 ≤ error v w := by unfold error; positivity
  have hn : 2 / c ^ 2 < ((N + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hlen := (div_lt_iff₀ (by positivity : 0 < c ^ 2)).mp hn
  have hi : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith [mul_lt_mul_of_pos_left hlen hi]

omit [Fintype ι] in
/-- In the complex case the radial polynomial uses only real linear
combinations, multiplication and conjugation. -/
theorem radial_mem (p : Polynomial ℝ) {y : ι → ℂ}
    (A : StarSubalgebra ℝ (ι → ℂ)) (hy : y ∈ A) :
    (fun i => radial p (y i)) ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert add_mem hp hq using 1
    funext i
    simp [radial, add_smul]
  | monomial n a =>
    have h : a • ((y * star y) ^ n * y) ∈ A :=
      A.smul_mem (mul_mem (pow_mem (mul_mem hy (star_mem hy)) n) hy) a
    convert h using 1
    funext i
    simp only [radial, Polynomial.eval_monomial, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

/-- Every iterate lies in every conjugation-closed algebra containing the atoms. -/
theorem iteration_mem {p : Polynomial ℝ} {c : ℝ} {v w : ι → ℂ}
    {atoms : Set (ι → ℂ)} {good : (ι → ℂ) → Prop} {n : ℕ}
    (it : Iteration p c v atoms good n w)
    (A : StarSubalgebra ℝ (ι → ℂ)) (hatoms : atoms ⊆ A) : w ∈ A := by
  induction it with
  | start => exact zero_mem A
  | step _ _ ha _ _ ih => exact radial_mem p A (add_mem ih (A.smul_mem (hatoms ha) c))

/-- Choose a single polynomial before the digit group and the target.
Provided a failing residual admits a correlated bounded atom, this gives
the bounded structured term, the residual bound, and a finite construction
whose number of steps is independent of the alphabet. -/
theorem bounded_approximation {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ p : Polynomial ℝ, ∀ {α : Type} [Fintype α] [Nonempty α]
      (v : α → ℂ) (atoms : Set (α → ℂ)) (good : (α → ℂ) → Prop),
      Bounded v →
      (∀ w, Bounded w → ¬ good w → ∃ ψ ∈ atoms, Bounded ψ ∧ Correlates c v w ψ) →
      ∃ n ≤ ⌈2 / c ^ 2⌉₊, ∃ w, Iteration p c v atoms good n w ∧ Bounded w ∧
        (∀ i, ‖v i - w i‖ ≤ 2) ∧ good w ∧
        (∀ A : StarSubalgebra ℝ (α → ℂ), atoms ⊆ A → w ∈ A) := by
  obtain ⟨p, hp⟩ := exists_fitting_polynomial ℂ hc
  refine ⟨p, ?_⟩
  intro α _ _ v atoms good hv horacle
  obtain ⟨n, hn, w, it, hw, hg⟩ := terminal hp hc hc1 hv horacle
  refine ⟨n, hn, w, it, hw, ?_, hg, iteration_mem it⟩
  intro i
  linarith [norm_sub_le (v i) (w i), hv i, hw i]

end
end Niceness.Audit.Energy
