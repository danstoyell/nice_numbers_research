import Mathlib

/-!
# Finite estimates for the contour argument in Section 11

The discrepancy is an arbitrary complex-linear functional on functions of a
word. Its product estimates are explicit hypotheses. The predicate `Small`
represents the simultaneous uniformity bounds on a normalized mask.
No independence, positivity or norm bound on the functional is used.
-/

noncomputable section
namespace Niceness.Audit.Contour

open Finset Real

variable {α : Type*} {b : ℕ}

/-- The product of one mask per position, evaluated on a word. -/
def wordProduct (f : Fin b → α → ℂ) (x : Fin b → α) : ℂ :=
  ∏ i, f i (x i)

abbrev Discrepancy (b : ℕ) (α : Type*) := ((Fin b → α) → ℂ) →ₗ[ℂ] ℂ

def Bounded (u : α → ℂ) : Prop := ∀ d, ‖u d‖ ≤ 1

/-- At most ρb exceptions to a common digit mask. -/
def CommonMask (D : Discrepancy b α) (ρ c : ℝ) : Prop :=
  ∀ f : Fin b → α → ℂ, (∀ i, Bounded (f i)) →
    ∀ u : α → ℂ, Bounded u →
    ∀ S : Finset (Fin b), (S.card : ℝ) ≤ ρ*b → (∀ i ∉ S, f i = u) →
      ‖D (wordProduct f)‖ ≤ exp (-c*b)

/-- At least λb designated positions with small normalized masks. -/
def ManySmall (D : Discrepancy b α) (Small : (α → ℂ) → Prop) (lam A : ℝ) : Prop :=
  ∀ f : Fin b → α → ℂ, (∀ i, Bounded (f i)) →
    ∀ S : Finset (Fin b), lam*b ≤ S.card → (∀ i ∈ S, Small (f i)) →
      ‖D (wordProduct f)‖ ≤ exp (-A*b)

def branch (w g : Fin b → α → ℂ) (S : Finset (Fin b)) (i : Fin b) : α → ℂ :=
  if i ∈ S then g i else w i

theorem branch_bounded {w g : Fin b → α → ℂ}
    (hw : ∀ i, Bounded (w i)) (hg : ∀ i, Bounded (g i)) (S : Finset (Fin b)) :
    ∀ i, Bounded (branch w g S i) := by
  intro i
  unfold branch
  split
  · exact hg i
  · exact hw i

/-- Exact expansion with two normalizing factors. -/
theorem expansion (D : Discrepancy b α) (w g : Fin b → α → ℂ) (B G : ℝ) :
    D (wordProduct (fun i d => (B : ℂ) * w i d + (G : ℂ) * g i d)) =
      ∑ S ∈ (univ : Finset (Fin b)).powerset,
        ((G : ℂ)^S.card * (B : ℂ)^(b-S.card)) * D (wordProduct (branch w g S)) := by
  have h : wordProduct (fun i d => (B : ℂ) * w i d + (G : ℂ) * g i d) =
      ∑ S ∈ (univ : Finset (Fin b)).powerset,
        ((G : ℂ)^S.card * (B : ℂ)^(b-S.card)) • wordProduct (branch w g S) := by
    funext x
    rw [wordProduct, Finset.sum_apply (M := fun _ => ℂ) x]
    simp_rw [add_comm ((B : ℂ) * _) ((G : ℂ) * _)]
    rw [prod_add (fun i => (G : ℂ) * g i (x i)) (fun i => (B : ℂ) * w i (x i))]
    refine sum_congr rfl ?_
    intro S _
    rw [Pi.smul_apply, smul_eq_mul, wordProduct, ← prod_sdiff (subset_univ S)]
    have h₁ : (∏ i ∈ S, branch w g S i (x i)) = ∏ i ∈ S, g i (x i) := by
      exact prod_congr rfl (fun i hi => by simp [branch, hi])
    have h₂ : (∏ i ∈ univ \ S, branch w g S i (x i)) = ∏ i ∈ univ \ S, w i (x i) := by
      exact prod_congr rfl (fun i hi => by simp [branch, (mem_sdiff.mp hi).2])
    rw [h₁, h₂, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    ring
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem expansion_bound (D : Discrepancy b α) (w g : Fin b → α → ℂ)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ‖D (wordProduct (fun i d => (B : ℂ) * w i d + (G : ℂ) * g i d))‖ ≤
      ∑ S ∈ (univ : Finset (Fin b)).powerset,
        G^S.card * B^(b-S.card) * ‖D (wordProduct (branch w g S))‖ := by
  rw [expansion]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro S _
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG,
    abs_of_nonneg hB, le_refl]

/-- Summing over subsets with weight t per selected position. -/
theorem subset_sum (b : ℕ) (t : ℝ) :
    ∑ S ∈ (univ : Finset (Fin b)).powerset, t^S.card = (1+t)^b := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (prod_one_add (f := fun _ : Fin b => t) univ).symm

/-- A single density works for all b. The exponential tilt with parameter
c/8 avoids estimates for individual binomial coefficients. -/
theorem choose_density {c X ρ : ℝ} (hc : 0 < c) (hX : 0 < X) (hρ : 0 < ρ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < ρ ∧ ∀ b j : ℕ, (j : ℝ) ≤ lam*b →
      X^j ≤ exp (c/8*b) * (c/8)^j := by
  let t := c/8
  have ht : 0 < t := by unfold t; positivity
  let L := 1 + |log (X/t)|
  have hL : 0 < L := by unfold L; positivity
  let lam := min (ρ/2) (t/L)
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  refine ⟨lam, hlam, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  intro b j hj
  have hlog : log (X/t) ≤ L := by
    unfold L
    linarith [le_abs_self (log (X/t))]
  have hlt : lam * L ≤ t := (le_div_iff₀ hL).mp (min_le_right _ _)
  have h : (j : ℝ) * log (X/t) ≤ t * b := by
    calc
      _ ≤ (j : ℝ) * L := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (lam*b) * L := mul_le_mul_of_nonneg_right hj hL.le
      _ = lam*L*b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlt (by positivity)
  change X^j ≤ exp (t*b) * t^j
  rw [← div_le_iff₀ (by positivity), ← div_pow]
  exact (show (X/t)^j = exp (j * log (X/t)) by
    rw [exp_nat_mul, exp_log (by positivity)]).le.trans (exp_le_exp.mpr h)

def CostBound (b : ℕ) (c X lam : ℝ) : Prop :=
  (∑ S ∈ (univ : Finset (Fin b)).powerset with (S.card : ℝ) ≤ lam*b, X^S.card)
    ≤ exp (c*b/4)

theorem subset_cost {c X lam : ℝ} (hc : 0 < c)
    (h : ∀ j : ℕ, (j : ℝ) ≤ lam*b → X^j ≤ exp (c/8*b) * (c/8)^j) :
    CostBound b c X lam := by
  unfold CostBound
  let P := (univ : Finset (Fin b)).powerset
  calc
    _ ≤ ∑ S ∈ P with (S.card : ℝ) ≤ lam*b, exp (c/8*b) * (c/8)^S.card :=
      sum_le_sum (fun S hS => h _ (mem_filter.mp hS).2)
    _ ≤ ∑ S ∈ P, exp (c/8*b) * (c/8)^S.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = exp (c/8*b) * (1+c/8)^b := by rw [← mul_sum, subset_sum]
    _ ≤ exp (c/8*b) * exp (c/8)^b := by
      have hbase : 1+c/8 ≤ exp (c/8) := by linarith [add_one_le_exp (c/8)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

/-- Replacing the two scales by their ratio costs at most (G/r)^j. -/
theorem scale_bound {r B G : ℝ} (hr : 0 < r) (hrB : r ≤ B) (hG : 0 ≤ G)
    {j : ℕ} (hj : j ≤ b) :
    G^j * B^(b-j) ≤ B^b * (G/r)^j := by
  have hB := hr.trans_le hrB
  calc
    _ = B^b * (G/B)^j := by
      rw [div_pow, ← Nat.sub_add_cancel hj, Nat.add_sub_cancel, pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hG hr hrB) _) (by positivity)

/-- The 2^b choices of a subset and the per-digit scale 2K are paid
for by adding log(4K) to the rate in the many-small estimate. -/
theorem absorb_dense (b : ℕ) {K : ℝ} (hK : 0 < K) :
    (2:ℝ)^b * ((2*K)^b * exp (-(100+log (4*K))*b)) = exp (-100*b) := by
  rw [← mul_assoc, ← mul_pow, show (2:ℝ) * (2*K) = 4*K by ring]
  have hpow : (4*K)^b = exp (b * log (4*K)) := by rw [exp_nat_mul, exp_log (by positivity)]
  rw [hpow, ← exp_add]
  congr 1
  ring

private theorem size_le (S : Finset (Fin b)) : S.card ≤ b := by
  simpa using card_le_univ S

/-- Expansion at normalized masks. For few selected positions we use the
common mask w. For the other branches each selected position carries the
same small mask g. -/
theorem normalized_bound {D : Discrepancy b α} {Small : (α → ℂ) → Prop}
    {c K r B ρ lam : ℝ} (hr : 0 < r) (hrB : r ≤ B) (hBK : B ≤ K)
    (hlam : lam ≤ ρ) (hcost : CostBound b c (2*K/r) lam)
    (hcommon : CommonMask D ρ c) (hmany : ManySmall D Small lam (100 + log (4*K)))
    {w g : α → ℂ} (hw : Bounded w) (hg : Bounded g) (hs : Small g) :
    ‖D (wordProduct (fun _ d => (B : ℂ)*w d + ((2*K : ℝ) : ℂ)*g d))‖ ≤
      B^b * exp (-3*c*b/4) + exp (-100*b) := by
  have hB := hr.trans_le hrB
  have hK := hB.trans_le hBK
  have hG : 0 < 2*K := by positivity
  let P := (univ : Finset (Fin b)).powerset
  let F := branch (fun _ : Fin b => w) (fun _ => g)
  have hF : ∀ S i, Bounded (F S i) :=
    branch_bounded (fun _ => hw) (fun _ => hg)
  refine (expansion_bound D (fun _ => w) (fun _ => g) hB.le hG.le).trans ?_
  rw [← sum_filter_add_sum_filter_not P (fun S => (S.card : ℝ) ≤ lam*b)]
  apply add_le_add
  · calc
      _ ≤ ∑ S ∈ P with (S.card : ℝ) ≤ lam*b,
            B^b * exp (-c*b) * (2*K/r)^S.card := by
        refine sum_le_sum ?_
        intro S hS
        have hsize := (mem_filter.mp hS).2.trans
          (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg b))
        have hest := hcommon (F S) (hF S) w hw S hsize
          (fun i hi => by simp [F, branch, hi])
        refine (mul_le_mul (scale_bound hr hrB hG.le (size_le S)) hest
          (norm_nonneg _) (by positivity)).trans_eq ?_
        ring
      _ ≤ B^b * exp (-c*b) * exp (c*b/4) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring
  · calc
      _ ≤ ∑ _S ∈ P with ¬ ((_S.card : ℝ) ≤ lam*b),
          (2*K)^b * exp (-(100 + log (4*K))*b) := by
        refine sum_le_sum ?_
        intro S hS
        have hsize := le_of_not_ge (mem_filter.mp hS).2
        have hest := hmany (F S) (hF S) S hsize (fun i hi => by simpa [F, branch, hi] using hs)
        have hscale : (2*K)^S.card * B^(b-S.card) ≤ (2*K)^b := by
          calc
            _ ≤ (2*K)^S.card * (2*K)^(b-S.card) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (by linarith) _) (by positivity)
            _ = _ := by rw [← pow_add, Nat.add_sub_of_le (size_le S)]
        exact mul_le_mul hscale hest (norm_nonneg _) (by positivity)
      _ ≤ ∑ _S ∈ P, (2*K)^b * exp (-(100 + log (4*K))*b) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by
        unfold P
        rw [sum_const, nsmul_eq_mul, card_powerset, card_univ, Fintype.card_fin]
        push_cast
        exact absorb_dense b hK

def normalize (u : α → ℂ) (B : ℝ) : α → ℂ := fun d => u d / (B : ℂ)

theorem bounded_normalize {u : α → ℂ} {B : ℝ} (hB : 0 < B) (hu : ∀ d, ‖u d‖ ≤ B) :
    Bounded (normalize u B) := by
  intro d
  rw [normalize, norm_div, Complex.norm_of_nonneg hB.le, div_le_iff₀ hB, one_mul]
  exact hu d

/-- Apply the estimate to the original label vector z, with the structured
approximation v extended by zero. The complementary mask includes any
fixed unit-circle coordinates. -/
theorem polydisc_bound {D : Discrepancy b α} {Small : (α → ℂ) → Prop}
    {c K r H ρ lam : ℝ} (hr : 0 < r) (hrK : r ≤ K) (hH : 0 ≤ H)
    (hlam : lam ≤ ρ) (hcost : CostBound b c (2*K/r) lam)
    (hcommon : CommonMask D ρ c) (hmany : ManySmall D Small lam (100 + log (4*K)))
    {z v : α → ℂ} (hz : ∀ d, ‖z d‖ ≤ K) (hv : ∀ d, ‖v d‖ ≤ min K (H+r))
    (hs : Small (normalize (z-v) (2*K))) :
    ‖D (wordProduct (fun _ => z))‖ ≤
      (min K (H+r))^b * exp (-3*c*b/4) + exp (-100*b) := by
  let B := min K (H+r)
  have hrB : r ≤ B := le_min hrK (by linarith)
  have hB := hr.trans_le hrB
  have hK := hr.trans_le hrK
  have hG : 0 < 2*K := by positivity
  have hv' := bounded_normalize hB hv
  have hg := bounded_normalize (u := z-v) hG (by
    intro d
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [hz d, (hv d).trans (min_le_left _ _)]))
  have h := normalized_bound hr hrB (min_le_left _ _) hlam hcost hcommon hmany hv' hg hs
  have h₁ : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have h₂ : ((2*K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have heq : (fun (_ : Fin b) d => (B : ℂ) * normalize v B d +
      ((2*K : ℝ) : ℂ) * normalize (z-v) (2*K) d) = fun _ => z := by
    funext _ d
    rw [normalize, normalize, mul_div_cancel₀ _ h₁, mul_div_cancel₀ _ h₂,
      Pi.sub_apply, add_sub_cancel]
  rw [heq] at h
  exact h

/-- Number of labels set aside before applying the singleton contour. -/
theorem singleton_bound {D : Discrepancy b α} {Small : (α → ℂ) → Prop}
    {c K r H ρ lam : ℝ} (hr : 0 < r) (hrK : r ≤ K) (hH : 0 ≤ H)
    (hlam : lam ≤ ρ) (hcost : CostBound b c (2*K/r) lam)
    (hcommon : CommonMask D ρ c) (hmany : ManySmall D Small lam (100 + log (4*K)))
    {z v : α → ℂ} (hz : ∀ d, ‖z d‖ ≤ K) (hv : ∀ d, ‖v d‖ ≤ min K (H+r))
    (hs : Small (normalize (z-v) (2*K))) {m : ℕ} (hm : m ≤ b) :
    ‖D (wordProduct (fun _ => z))‖ ≤
      K^m * (H+r)^(b-m) * exp (-3*c*b/4) + exp (-100*b) := by
  refine (polydisc_bound hr hrK hH hlam hcost hcommon hmany hz hv hs).trans ?_
  have hB : 0 ≤ min K (H+r) := le_min (hr.le.trans hrK) (by positivity)
  have hpow : (min K (H+r))^b ≤ K^m * (H+r)^(b-m) := by
    calc
      _ = (min K (H+r))^m * (min K (H+r))^(b-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hB (min_le_left _ _) _)
        (pow_le_pow_left₀ hB (min_le_right _ _) _) (pow_nonneg hB _)
        (pow_nonneg (hr.le.trans hrK) _)
  exact add_le_add (mul_le_mul_of_nonneg_right hpow (exp_pos _).le) le_rfl

/-- Both polydisc estimates with a single fixed density chosen after the
common-mask rate and the contour parameters. No threshold in b is needed
for the finite expansion. -/
theorem contour_inputs {c K r ρ : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hrK : r ≤ K) (hρ : 0 < ρ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < ρ ∧ ∀ b : ℕ, ∀ D : Discrepancy b (Fin b),
      ∀ Small : (Fin b → ℂ) → Prop, CommonMask D ρ c →
      ManySmall D Small lam (100 + log (4*K)) →
      ∀ H : ℝ, 0 ≤ H → ∀ z v : Fin b → ℂ,
      (∀ d, ‖z d‖ ≤ K) → (∀ d, ‖v d‖ ≤ min K (H+r)) →
      Small (normalize (z-v) (2*K)) →
      ‖D (wordProduct (fun _ => z))‖ ≤ (H+r)^b * exp (-3*c*b/4) + exp (-100*b) ∧
      (4 ≤ b → ‖D (wordProduct (fun _ => z))‖ ≤
        K^4 * (H+r)^(b-4) * exp (-3*c*b/4) + exp (-100*b)) := by
  have hK := hr.trans_le hrK
  obtain ⟨lam, hp, hl, h⟩ := choose_density (X := 2*K/r) hc (by positivity) hρ
  refine ⟨lam, hp, hl, ?_⟩
  intro b D Small hcommon hmany H hH z v hz hv hs
  have hcost := subset_cost hc (h b)
  constructor
  · simpa using singleton_bound hr hrK hH hl.le hcost hcommon hmany hz hv hs (Nat.zero_le b)
  · exact fun hb => singleton_bound hr hrK hH hl.le hcost hcommon hmany hz hv hs hb

/-- The numerical conclusion after the additive-error version of Lemma 1
with ε=c/8. This lemma does not assume a particular coefficient integral. -/
theorem coefficient_rate {c K : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hK : 1 ≤ K) :
    ∃ N : ℕ, ∀ b ≥ N, ∀ m : ℕ, m ≤ 4 → m ≤ b →
      K^m * exp (-3*c*b/4) * exp ((-1+c/8)*((b-m : ℕ) : ℝ)) +
      exp (-100*b) * exp (c/8*((b-m : ℕ) : ℝ)) ≤ exp (-(1+c/3)*b) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4 * (log K + 1) + 1) * 4 / c)
  refine ⟨max N 1, ?_⟩
  intro b hb m hm hm'
  have hbN : (N : ℝ) ≤ b := by exact_mod_cast (le_trans (le_max_left _ _) hb)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (le_trans (le_max_right _ _) hb)
  have hm₄ : (m : ℝ) ≤ 4 := by exact_mod_cast hm
  have hbig := (div_lt_iff₀ hc).mp (hN.trans_le hbN)
  have hK' := zero_lt_one.trans_le hK
  have hp : K^m = exp (m * log K) := by rw [exp_nat_mul, exp_log hK']
  rw [Nat.cast_sub hm', hp, ← exp_add, ← exp_add, ← exp_add]
  let T := -(1+c/3)*b
  have hlog := mul_le_mul_of_nonneg_right hm₄ (log_nonneg hK)
  have hb₀ := Nat.cast_nonneg (α := ℝ) b
  have hm₀ := Nat.cast_nonneg (α := ℝ) m
  calc
    _ ≤ exp (T-1) + exp (T-1) := by
      apply add_le_add <;> rw [exp_le_exp] <;> unfold T
      · linarith [mul_nonneg hc.le hm₀, mul_nonneg hc.le hb₀]
      · linarith [mul_nonneg hc.le hm₀, mul_le_mul_of_nonneg_right hc₁ hb₀]
    _ ≤ exp 1 * exp (T-1) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_sub_cancel]

/-- A mask-by-mask character test accommodates a different phased real
character at each nonexceptional position. -/
def SparseComparison (D : Discrepancy b α) (Character : (α → ℂ) → Prop) (ρ : ℝ) : Prop :=
  ∀ f : Fin b → α → ℂ, (∀ i, Bounded (f i)) →
    ∀ T : Finset (Fin b), (T.card : ℝ) ≤ ρ*b → (∀ i ∉ T, Character (f i)) →
      ‖D (wordProduct f)‖ ≤ exp (-100*b)

/-- The near-character case of the common-mask estimate. The two sets of
exceptions need not be disjoint. A selected position already in T gives
a zero product, so no property of the predicate at zero is needed. -/
theorem near_bound {D : Discrepancy b α} {Character Small : (α → ℂ) → Prop}
    {ρ : ℝ} (hsparse : SparseComparison D Character ρ)
    (hmany : ManySmall D Small (ρ/2) 100)
    {f : Fin b → α → ℂ} (hf : ∀ i, Bounded (f i)) {T : Finset (Fin b)}
    (hT : (T.card : ℝ) ≤ ρ/2*b) {χ w : α → ℂ}
    (hχ : Bounded χ) (hc : Character χ) (hw : Bounded w) (hs : Small w)
    (hdecomp : ∀ i ∉ T, ∀ d, f i d = χ d + 2 * w d) :
    ‖D (wordProduct f)‖ ≤ exp (-98*b) := by
  let W : Fin b → α → ℂ := fun i => if i ∈ T then f i else χ
  let G : Fin b → α → ℂ := fun i => if i ∈ T then 0 else w
  have hW : ∀ i, Bounded (W i) := by
    intro i
    unfold W
    split
    · exact hf i
    · exact hχ
  have hG : ∀ i, Bounded (G i) := by
    intro i
    unfold G
    split
    · simp [Bounded]
    · exact hw
  have heq : f = (fun i d => ((1 : ℝ) : ℂ) * W i d + ((2 : ℝ) : ℂ) * G i d) := by
    funext i d
    by_cases hi : i ∈ T
    · simp [W, G, hi]
    · simp [W, G, hi, hdecomp i hi]
  have hterm : ∀ S : Finset (Fin b), ‖D (wordProduct (branch W G S))‖ ≤ exp (-100*b) := by
    intro S
    have hF := branch_bounded hW hG S
    by_cases hsmall : (S.card : ℝ) ≤ ρ/2*b
    · apply hsparse _ hF (T ∪ S)
      · have hcard : ((T ∪ S).card : ℝ) ≤ T.card + (S.card : ℝ) := by
          exact_mod_cast card_union_le T S
        linarith
      · intro i hi
        have h₁ : i ∉ T := fun h => hi (mem_union_left _ h)
        have h₂ : i ∉ S := fun h => hi (mem_union_right _ h)
        simpa [branch, h₂, W, h₁] using hc
    · by_cases hzero : ∃ i ∈ S, i ∈ T
      · obtain ⟨i, hi, hit⟩ := hzero
        have hprod : wordProduct (branch W G S) = 0 := by
          funext x
          exact prod_eq_zero (mem_univ i) (by simp [branch, hi, G, hit])
        rw [hprod, map_zero, norm_zero]
        exact (exp_pos _).le
      · apply hmany _ hF S (le_of_not_ge hsmall)
        intro i hi
        have hit : i ∉ T := fun h => hzero ⟨i, hi, h⟩
        simpa [branch, hi, G, hit] using hs
  rw [heq]
  refine (expansion_bound D W G (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ ∑ S ∈ (univ : Finset (Fin b)).powerset, (2:ℝ)^S.card * exp (-100*b) := by
      refine sum_le_sum ?_
      intro S _
      rw [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (hterm S) (by positivity)
    _ = (3:ℝ)^b * exp (-100*b) := by rw [← sum_mul, subset_sum]; norm_num
    _ ≤ exp 2 ^ b * exp (-100*b) := by
      have ht : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht _) (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

/-- Each bounded common mask either admits the near-character decomposition
or satisfies a separate estimate for the far case. -/
theorem common_of_split {D : Discrepancy b α} {Character Small : (α → ℂ) → Prop}
    {ρ ρ₁ c : ℝ} (hr : ρ₁ ≤ ρ/2) (hc : c ≤ 1)
    (hsparse : SparseComparison D Character ρ)
    (hmany : ManySmall D Small (ρ/2) 100)
    (hsplit : ∀ u : α → ℂ, Bounded u →
      (∃ χ w, Bounded χ ∧ Character χ ∧ Bounded w ∧ Small w ∧ ∀ d, u d = χ d + 2 * w d) ∨
      (∀ f : Fin b → α → ℂ, (∀ i, Bounded (f i)) →
        ∀ T : Finset (Fin b), (T.card : ℝ) ≤ ρ₁*b → (∀ i ∉ T, f i = u) →
          ‖D (wordProduct f)‖ ≤ exp (-c*b))) :
    CommonMask D ρ₁ c := by
  intro f hf u hu T hT hmask
  rcases hsplit u hu with ⟨χ, w, hχ, hchar, hw, hs, heq⟩ | hfar
  · have hT' := hT.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg b))
    refine (near_bound hsparse hmany hf hT' hχ hchar hw hs ?_).trans ?_
    · intro i hi d
      rw [hmask i hi]
      exact heq d
    · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b))
  · exact hfar f hf T hT hmask

end Niceness.Audit.Contour
