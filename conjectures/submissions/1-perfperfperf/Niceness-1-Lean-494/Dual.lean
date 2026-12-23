import Energy

/-!
# Dual functions and the bounded approximation of Section 7

A cube vertex is the subset of directions whose bits are one. The empty
subset is the base vertex. All averages are normalized and allow repeated
or zero increments. The conclusion uses the power of the Gowers norm
directly, so no norm axioms or inverse theorem are assumed.
-/

noncomputable section
namespace Niceness.Audit.Dual

open Finset Energy
open scoped InnerProductSpace ComplexConjugate BigOperators

variable {G : Type} [AddCommGroup G]

/-- A single signed factor on an additive cube. -/
def vertex {j : ℕ} (f : G → ℂ) (x : G) (h : Fin j → G) (ω : Finset (Fin j)) : ℂ :=
  if Even ω.card then f (x + ∑ i ∈ ω, h i) else conj (f (x + ∑ i ∈ ω, h i))

@[simp] theorem vertex_empty {j : ℕ} (f : G → ℂ) (x : G) (h : Fin j → G) :
    vertex f x h ∅ = f x := by simp [vertex]

theorem vertex_bound {j : ℕ} {f : G → ℂ} (hf : Bounded f)
    (x : G) (h : Fin j → G) (ω : Finset (Fin j)) : ‖vertex f x h ω‖ ≤ 1 := by
  unfold vertex
  split
  · exact hf _
  · rw [RCLike.norm_conj]
    exact hf _

variable [Fintype G]

/-- The full normalized cube average, before taking the real part. -/
def cubeMean (j : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 x, 𝔼 h : Fin j → G, ∏ ω : Finset (Fin j), vertex f x h ω

def cubePower (j : ℕ) (f : G → ℂ) : ℝ := (cubeMean j f).re

/-- The dual function omits exactly the base vertex. -/
def dual (j : ℕ) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 h : Fin j → G, ∏ ω ∈ (univ : Finset (Finset (Fin j))).erase ∅, vertex f x h ω

/-- Complex conjugation gives the orientation used by the energy increment. -/
def atom (j : ℕ) (f : G → ℂ) (x : G) : ℂ := conj (dual j f x)

theorem dual_bound (j : ℕ) {f : G → ℂ} (hf : Bounded f) : Bounded (dual j f) := by
  intro x
  rw [dual, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  have hpos : 0 < (Fintype.card (Fin j → G) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (Fintype.card (Fin j → G) : ℝ) = ∑ _h : Fin j → G, (1 : ℝ) := by simp
  rw [hcard]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => vertex_bound hf x h ω)

theorem atom_bound (j : ℕ) {f : G → ℂ} (hf : Bounded f) : Bounded (atom j f) := by
  intro x
  rw [atom, RCLike.norm_conj]
  exact dual_bound j hf x

theorem dual_identity (j : ℕ) (f : G → ℂ) :
    cubeMean j f = 𝔼 x, f x * dual j f x := by
  apply expect_congr rfl
  intro x _
  rw [dual, mul_expect]
  apply expect_congr rfl
  intro h _
  rw [← mul_prod_erase _ (vertex f x h) (mem_univ ∅), vertex_empty]

theorem atom_identity (j : ℕ) (f : G → ℂ) :
    (𝔼 x, ⟪f x, atom j f x⟫_ℝ) = cubePower j f := by
  rw [cubePower, dual_identity, Complex.re_expect]
  apply expect_congr rfl
  intro x _
  rw [real_inner_comm, Complex.inner, atom, starRingEnd_self_apply]

def half (g : G → ℂ) : G → ℂ := fun x => g x / 2

omit [AddCommGroup G] [Fintype G] in
theorem half_residual_bound {v w : G → ℂ} (hv : Bounded v) (hw : Bounded w) :
    Bounded (half (v - w)) := by
  intro x
  rw [half, Pi.sub_apply, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  linarith [hv x, hw x, norm_sub_le (v x) (w x)]

theorem cubeMean_scale (j : ℕ) (g : G → ℂ) :
    cubeMean j g = 2 ^ (2 ^ j) * cubeMean j (half g) := by
  unfold cubeMean
  rw [mul_expect]
  apply expect_congr rfl
  intro x _
  rw [mul_expect]
  apply expect_congr rfl
  intro h _
  have he (ω : Finset (Fin j)) : vertex g x h ω = 2 * vertex (half g) x h ω := by
    unfold vertex half
    split
    · ring
    · rw [map_div₀, map_ofNat]
      ring
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_finset, Fintype.card_fin]

theorem cubePower_scale (j : ℕ) (g : G → ℂ) :
    cubePower j g = 2 ^ (2 ^ j) * cubePower j (half g) := by
  unfold cubePower
  rw [cubeMean_scale j g, show (2 : ℂ) ^ (2 ^ j) = ((2 ^ (2 ^ j) : ℝ) : ℂ) by simp]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- This is the exact correlation with an atom made from half the residual. -/
theorem residual_identity (j : ℕ) (g : G → ℂ) :
    (𝔼 x, ⟪g x, atom j (half g) x⟫_ℝ) = 2 * cubePower j (half g) := by
  rw [← atom_identity, mul_expect]
  apply expect_congr rfl
  intro x _
  rw [← real_inner_smul_left]
  have he : (2 : ℝ) • half g x = g x := by rw [Complex.real_smul, half]; push_cast; ring
  rw [he]

/-- Allowed atoms and the simultaneous residual estimate. -/
def atoms (G : Type) [AddCommGroup G] [Fintype G] (t : ℕ) : Set (G → ℂ) :=
  {ψ | ∃ j, 2 ≤ j ∧ j ≤ t ∧ ∃ f : G → ℂ, Bounded f ∧ ψ = atom j f}

def Good (t : ℕ) (δ : ℝ) (v w : G → ℂ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ t → cubePower j (v - w) ≤ δ ^ (2 ^ j)

/-- A group-independent correlation threshold, capped at one. -/
def threshold (t : ℕ) (δ : ℝ) : ℝ :=
  min 1 (2 * (min (δ / 2) 1) ^ (2 ^ t))

theorem threshold_pos (t : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < threshold t δ := by
  unfold threshold
  positivity

theorem threshold_le {j t : ℕ} (hjt : j ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    threshold t δ ≤ 2 * (δ / 2) ^ (2 ^ j) := by
  have h0 : 0 ≤ min (δ / 2) 1 := by positivity
  apply (min_le_right (1 : ℝ) _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hj : 2 ^ j ≤ (2 : ℕ) ^ t := Nat.pow_le_pow_right (by decide) hjt
  exact (pow_le_pow_of_le_one h0 (min_le_right _ _) hj).trans
    (pow_le_pow_left₀ h0 (min_le_left _ _) _)

/-- An explicit witness for every unsuccessful update. -/
theorem correlated_atom {v w : G → ℂ} {t : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hv : Bounded v) (hw : Bounded w) (hbad : ¬ Good t δ v w) :
    ∃ ψ ∈ atoms G t, Bounded ψ ∧ Correlates (threshold t δ) v w ψ := by
  unfold Good at hbad
  push Not at hbad
  obtain ⟨j, hj, hjt, hfail⟩ := hbad
  have hb := half_residual_bound hv hw
  refine ⟨atom j (half (v - w)), ⟨j, hj, hjt, _, hb, rfl⟩, atom_bound j hb, ?_⟩
  have hlo : (δ / 2) ^ (2 ^ j) < cubePower j (half (v - w)) := by
    rw [div_pow, div_lt_iff₀ (by positivity), mul_comm]
    rwa [cubePower_scale] at hfail
  have he : threshold t δ ≤ 𝔼 x, ⟪(v - w) x, atom j (half (v - w)) x⟫_ℝ := by
    rw [residual_identity]
    exact (threshold_le hjt hδ).trans (mul_le_mul_of_nonneg_left hlo.le (by norm_num))
  have npos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ npos, mul_comm] at he
  exact he

/-- Section 7 with no inverse theorem or assumed correlation input.
The polynomial and the iteration budget are fixed before the group. -/
theorem bounded_approximation (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (v : G → ℂ), Bounded v →
      ∃ n ≤ ⌈2 / (threshold t δ) ^ 2⌉₊, ∃ w,
        Iteration p (threshold t δ) v (atoms G t) (Good t δ v) n w ∧ Bounded w ∧
        (∀ i, ‖v i - w i‖ ≤ 2) ∧ Good t δ v w ∧
        (∀ A : StarSubalgebra ℝ (G → ℂ), atoms G t ⊆ A → w ∈ A) := by
  obtain ⟨p, hp⟩ := Energy.bounded_approximation (threshold_pos t hδ) (min_le_left _ _)
  refine ⟨p, ?_⟩
  intro G _ _ v hv
  exact hp v (atoms G t) (Good t δ v) hv (fun _ => correlated_atom hδ hv)

/-! ## Positivity and the equivalent norm statement -/

private theorem succ_powerset (j : ℕ) :
    ((univ : Finset (Fin j)).map (Fin.succEmb j)).powerset =
      (univ : Finset (Finset (Fin j))).map (mapEmbedding (Fin.succEmb j)).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro ω hω
    obtain ⟨s, _, rfl⟩ := mem_map.mp hω
    apply mem_powerset.mpr
    exact map_subset_map.mpr (subset_univ s)
  · simp only [card_map, card_powerset, card_univ, Fintype.card_finset, le_refl]

omit [Fintype G] in
/-- Splitting a cube along the first direction gives two opposite faces. -/
theorem split_cube {j : ℕ} (f : G → ℂ) (x s : G) (h : Fin j → G) :
    (∏ ω : Finset (Fin (j + 1)), vertex f x (Fin.cons s h) ω) =
      (∏ ω : Finset (Fin j), vertex f x h ω) *
        conj (∏ ω : Finset (Fin j), vertex f (x + s) h ω) := by
  have hzero (S : Finset (Fin j)) : 0 ∉ S.map (Fin.succEmb j) := by
    simp [Fin.succEmb]
  have hu : (univ : Finset (Finset (Fin (j + 1)))) =
      (insert 0 ((univ : Finset (Fin j)).map (Fin.succEmb j))).powerset := by
    rw [← powerset_univ, Fin.univ_succ j, cons_eq_insert]
    rfl
  rw [hu, prod_powerset_insert (hzero _), succ_powerset, prod_map, prod_map, map_prod]
  congr 1
  · apply prod_congr rfl
    intro ω _
    change vertex f x (Fin.cons s h) (ω.map (Fin.succEmb j)) = vertex f x h ω
    simp [vertex, sum_map, Fin.succEmb]
  · apply prod_congr rfl
    intro ω _
    change vertex f x (Fin.cons s h) (insert 0 (ω.map (Fin.succEmb j))) =
      conj (vertex f (x + s) h ω)
    rw [vertex, card_insert_of_notMem (hzero _), card_map,
      sum_insert (hzero _), sum_map]
    by_cases hω : Even ω.card <;>
      simp [vertex, hω, Nat.even_add_one, Fin.succEmb, add_assoc]

omit [AddCommGroup G] in
private theorem mean_cons (j : ℕ) (F : (Fin (j + 1) → G) → ℂ) :
    (𝔼 h, F h) = 𝔼 h : Fin j → G, 𝔼 s : G, F (Fin.cons s h) := by
  let e := Fin.consEquiv (fun _ : Fin (j + 1) => G)
  rw [← Fintype.expect_equiv e (fun u => F (e u)) F (fun _ => rfl),
    ← univ_product_univ, expect_product, expect_comm]
  rfl

private theorem mean_pair (g : G → ℂ) :
    (𝔼 x, 𝔼 s, g x * conj (g (x + s))) = ((‖𝔼 x, g x‖ ^ 2 : ℝ) : ℂ) := by
  have ht (x : G) : (𝔼 s, conj (g (x + s))) = conj (𝔼 y, g y) := by
    rw [Fintype.expect_equiv (Equiv.addLeft x) (fun s => conj (g (x + s)))
      (fun y => conj (g y)) (fun _ => rfl)]
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  simp_rw [← mul_expect, ht]
  rw [← expect_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The full average is real and nonnegative in every positive order. -/
theorem cubeMean_succ (j : ℕ) (f : G → ℂ) :
    cubeMean (j + 1) f =
      𝔼 h : Fin j → G, ((‖𝔼 x, ∏ ω : Finset (Fin j), vertex f x h ω‖ ^ 2 : ℝ) : ℂ) := by
  unfold cubeMean
  simp_rw [mean_cons j, split_cube]
  rw [expect_comm]
  apply expect_congr rfl
  intro h _
  exact mean_pair (fun x => ∏ ω : Finset (Fin j), vertex f x h ω)

theorem cubePower_nonneg {j : ℕ} (hj : 0 < j) (f : G → ℂ) : 0 ≤ cubePower j f := by
  cases j with
  | zero => omega
  | succ j =>
    rw [cubePower, cubeMean_succ, Complex.re_expect]
    apply expect_nonneg
    intro h _
    rw [Complex.ofReal_re]
    exact sq_nonneg _

def gowersNorm (j : ℕ) (f : G → ℂ) : ℝ :=
  (cubePower j f) ^ (((2 ^ j : ℕ) : ℝ)⁻¹)

theorem gowersNorm_pow {j : ℕ} (hj : 0 < j) (f : G → ℂ) :
    gowersNorm j f ^ (2 ^ j) = cubePower j f :=
  Real.rpow_inv_natCast_pow (cubePower_nonneg hj f) (by positivity)

theorem Good.norm_le {v w : G → ℂ} {t j : ℕ} {δ : ℝ} (h : Good t δ v w)
    (hδ : 0 < δ) (hj : 2 ≤ j) (hjt : j ≤ t) : gowersNorm j (v - w) ≤ δ := by
  unfold gowersNorm
  apply (Real.rpow_le_rpow (cubePower_nonneg (by omega) _) (h j hj hjt) (by positivity)).trans
  exact (Real.pow_rpow_inv_natCast hδ.le (show (2 ^ j : ℕ) ≠ 0 by positivity)).le

/-- The decomposition in norm form. The same polynomial and step budget
work for all finite abelian groups, in particular every digit group. -/
theorem norm_approximation (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (v : G → ℂ), Bounded v →
      ∃ (w g : G → ℂ), v = w + g ∧ Bounded w ∧ (∀ i, ‖g i‖ ≤ 2) ∧
        (∀ j, 2 ≤ j → j ≤ t → gowersNorm j g ≤ δ) ∧
        (∀ A : StarSubalgebra ℝ (G → ℂ), atoms G t ⊆ A → w ∈ A) ∧
        ∃ n ≤ ⌈2 / (threshold t δ) ^ 2⌉₊,
          Iteration p (threshold t δ) v (atoms G t) (Good t δ v) n w := by
  obtain ⟨p, hp⟩ := bounded_approximation t hδ
  refine ⟨p, ?_⟩
  intro G _ _ v hv
  obtain ⟨n, hn, w, it, hw, hres, hg, hmem⟩ := hp v hv
  exact ⟨w, v - w, by abel, hw, hres, fun _ hj hjt => hg.norm_le hδ hj hjt,
    hmem, n, hn, it⟩

end Niceness.Audit.Dual
