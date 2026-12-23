import NicenessConjectures.Lemmas

/-!
# Binary expansion and the discarded terms in Section 9

The set I lists the positions to expand. For a subset S, choose g on S
and w elsewhere. The factor F collects all positions outside I. The law
of the root is arbitrary and no independence of the digits is assumed.
-/

noncomputable section
namespace Niceness.Audit.Binary

open Finset

variable {ι Ω : Type*} [DecidableEq ι]

/-- A finite weighted expectation. The identities below even allow
unnormalized or signed real weights. -/
def mean (R : Finset Ω) (μ : Ω → ℝ) (f : Ω → ℂ) : ℂ :=
  ∑ x ∈ R, (μ x : ℂ) * f x

def full (I : Finset ι) (F : Ω → ℂ) (w g : ι → Ω → ℂ) (x : Ω) : ℂ :=
  F x * ∏ i ∈ I, (w i x + g i x)

def branch (I S : Finset ι) (F : Ω → ℂ) (w g : ι → Ω → ℂ) (x : Ω) : ℂ :=
  F x * ((∏ i ∈ S, g i x) * ∏ i ∈ I \ S, w i x)

def normalized (I S : Finset ι) (F : Ω → ℂ) (w g : ι → Ω → ℂ) : Ω → ℂ :=
  branch I S F w (fun i x => g i x / 2)

def truncated (R : Finset Ω) (μ : Ω → ℝ) (I : Finset ι) (k : ℕ)
    (F : Ω → ℂ) (w g : ι → Ω → ℂ) : ℂ :=
  ∑ S ∈ I.powerset with S.card < k, mean R μ (branch I S F w g)

theorem pointwise_expansion (I : Finset ι) (F : Ω → ℂ) (w g : ι → Ω → ℂ) (x : Ω) :
    full I F w g x = ∑ S ∈ I.powerset, branch I S F w g x := by
  unfold full branch
  simp_rw [add_comm (w _ x) (g _ x)]
  rw [prod_add (fun i => g i x) (fun i => w i x), mul_sum]

theorem mean_expansion (R : Finset Ω) (μ : Ω → ℝ) (I : Finset ι)
    (F : Ω → ℂ) (w g : ι → Ω → ℂ) :
    mean R μ (full I F w g) = ∑ S ∈ I.powerset, mean R μ (branch I S F w g) := by
  unfold mean
  simp_rw [pointwise_expansion, mul_sum]
  rw [sum_comm]

theorem normalize_branch (R : Finset Ω) (μ : Ω → ℝ) (I S : Finset ι)
    (F : Ω → ℂ) (w g : ι → Ω → ℂ) :
    mean R μ (branch I S F w g) = (2 : ℂ)^S.card * mean R μ (normalized I S F w g) := by
  unfold mean normalized branch
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [prod_div_distrib, prod_const]
  field_simp

/-- Each normalized product is bounded by its outside factor. -/
theorem normalized_bound {I S : Finset ι} (hS : S ⊆ I)
    (F : Ω → ℂ) {w g : ι → Ω → ℂ} {x : Ω}
    (hw : ∀ i ∈ I, ‖w i x‖ ≤ 1) (hg : ∀ i ∈ I, ‖g i x‖ ≤ 2) :
    ‖normalized I S F w g x‖ ≤ ‖F x‖ := by
  have h₁ : (∏ i ∈ S, ‖g i x / 2‖) ≤ 1 := by
    apply prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i hi
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hg i (hS hi))
  have h₂ : (∏ i ∈ I \ S, ‖w i x‖) ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i hi => hw i (mem_sdiff.mp hi).1)
  rw [normalized, branch, norm_mul, norm_mul, norm_prod, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_right (prod_nonneg (fun _ _ => norm_nonneg _)) h₂).trans h₁)

theorem normalized_mean_bound {I S : Finset ι} (hS : S ⊆ I)
    {R : Finset Ω} {μ : Ω → ℝ} (hμ : ∀ x ∈ R, 0 ≤ μ x) (hm : ∑ x ∈ R, μ x = 1)
    {F : Ω → ℂ} {w g : ι → Ω → ℂ}
    (hF : ∀ x ∈ R, ‖F x‖ ≤ 1) (hw : ∀ x ∈ R, ∀ i ∈ I, ‖w i x‖ ≤ 1)
    (hg : ∀ x ∈ R, ∀ i ∈ I, ‖g i x‖ ≤ 2) :
    ‖mean R μ (normalized I S F w g)‖ ≤ 1 := by
  unfold mean
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hm.le)
  intro x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ x hx)]
  exact mul_le_of_le_one_right (hμ x hx)
    ((normalized_bound hS F (hw x hx) (hg x hx)).trans (hF x hx))

omit [DecidableEq ι] in
/-- The exact sum of the costs incurred by dividing each remainder by two. -/
theorem total_cost (I : Finset ι) :
    ∑ S ∈ I.powerset, (2 : ℝ)^S.card = 3^I.card := by
  simpa only [prod_const, show (1 : ℝ)+2=3 by norm_num] using
    (prod_one_add (f := fun _ : ι => (2 : ℝ)) I).symm

/-- Only the terms containing at least k remainder positions are assumed
to satisfy the old estimate. The retained sum carries its actual weights. -/
theorem discard_bound (R : Finset Ω) (μ : Ω → ℝ) (I : Finset ι) (k : ℕ)
    (F : Ω → ℂ) (w g : ι → Ω → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ S ⊆ I, k ≤ S.card → ‖mean R μ (normalized I S F w g)‖ ≤ E) :
    ‖mean R μ (full I F w g) - truncated R μ I k F w g‖ ≤ 3^I.card * E := by
  unfold truncated
  rw [mean_expansion, ← sum_filter_add_sum_filter_not _ (fun S : Finset ι => S.card < k),
    add_sub_cancel_left]
  let T := I.powerset.filter (fun S => ¬ S.card < k)
  calc
    _ ≤ ∑ S ∈ T, ‖mean R μ (branch I S F w g)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ T, (2 : ℝ)^S.card * E := by
      apply sum_le_sum
      intro S hS
      have ⟨hi, hk⟩ := mem_filter.mp hS
      rw [normalize_branch, norm_mul, norm_pow, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hi) (le_of_not_gt hk)) (by positivity)
    _ ≤ ∑ S ∈ I.powerset, (2 : ℝ)^S.card * E :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← sum_mul, total_cost]

open scoped BigOperators

theorem uniform_mean (R : Finset Ω) (f : Ω → ℂ) :
    mean R (fun _ => (R.card : ℝ)⁻¹) f = 𝔼 x ∈ R, f x := by
  rw [mean, ← mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast,
    expect_eq_sum_div_card, div_eq_inv_mul]

theorem uniform_discard_bound (R : Finset Ω) (I : Finset ι) (k : ℕ)
    (F : Ω → ℂ) (w g : ι → Ω → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ S ⊆ I, k ≤ S.card → ‖𝔼 x ∈ R, normalized I S F w g x‖ ≤ E) :
    ‖(𝔼 x ∈ R, full I F w g x) -
      ∑ S ∈ I.powerset with S.card < k, 𝔼 x ∈ R, branch I S F w g x‖ ≤ 3^I.card * E := by
  have ht := discard_bound R (fun _ => (R.card : ℝ)⁻¹) I k F w g hE
    (fun S hS hk => by rw [uniform_mean]; exact h S hS hk)
  simpa only [truncated, uniform_mean] using ht

/-- The reserve of ten in the exponent more than pays the entire cost. -/
theorem absorb_cost {m b : ℕ} (hm : m ≤ b) (C : ℝ) :
    (3 : ℝ)^m * Real.exp (-(C+10)*b) ≤ Real.exp (-C*b) := by
  have h₃ : (3 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  calc
    _ ≤ Real.exp 10 ^ b * Real.exp (-(C+10)*b) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm).trans
        (pow_le_pow_left₀ (by norm_num) h₃ b)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

variable {J : Type*} [DecidableEq J]

omit [DecidableEq ι] in
/-- Assign each position to a previously covered region. If at least k
positions are selected, some region supplies at least r of those positions,
provided the number of regions times r does not exceed k. -/
theorem region_pigeonhole (S : Finset ι) (P : Finset J) (reg : ι → J)
    (hp : P.Nonempty) (hreg : ∀ i ∈ S, reg i ∈ P) {r : ℕ} (hsize : P.card * r ≤ S.card) :
    ∃ j ∈ P, r ≤ (S.filter (fun i => reg i = j)).card := by
  have hsum := sum_card_fiberwise_eq_card_filter S P reg
  rw [filter_true_of_mem hreg] at hsum
  by_contra! h
  have hlt : (∑ j ∈ P, (S.filter (fun i => reg i = j)).card) < ∑ _j ∈ P, r :=
    sum_lt_sum_of_nonempty hp h
  rw [hsum, sum_const, smul_eq_mul] at hlt
  exact (not_lt_of_ge hsize) hlt

/-- Apply the prior estimates before expanding any of the structured
approximants. The total omitted contribution is at most exp(−Cb). -/
theorem discard_by_region (R : Finset Ω) (μ : Ω → ℝ) (I : Finset ι)
    (F : Ω → ℂ) (w g : ι → Ω → ℂ) (P : Finset J) (reg : ι → J)
    {k r b : ℕ} (C : ℝ) (hb : I.card ≤ b) (hp : P.Nonempty)
    (hreg : ∀ i ∈ I, reg i ∈ P) (hsize : P.card * r ≤ k)
    (hprev : ∀ j ∈ P, ∀ S ⊆ I, r ≤ (S.filter (fun i => reg i = j)).card →
      ‖mean R μ (normalized I S F w g)‖ ≤ Real.exp (-(C+10)*b)) :
    ‖mean R μ (full I F w g) - truncated R μ I k F w g‖ ≤ Real.exp (-C*b) := by
  refine (discard_bound R μ I k F w g (Real.exp_pos _).le ?_).trans (absorb_cost hb C)
  intro S hS hk
  obtain ⟨j, hj, hn⟩ := region_pigeonhole S P reg hp
    (fun i hi => hreg i (hS hi)) (hsize.trans hk)
  exact hprev j hj S hS hn

end Niceness.Audit.Binary
