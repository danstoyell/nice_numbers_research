import PermAverage

/-!
# Exponential cancellation from disjoint groups of positions

A group contains a pivot. Transpose it with a uniformly chosen member of that
group, including itself. The phase multiplier is an average of ratios of
characters. For pairs these ratios are exact. For a group of auxiliary positions
at nearly equal frequencies they are approximated uniformly.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

variable {P D : Type*}

def transfer (F : P → D → ℂ) (i j : P) (e : P ↪ D) : ℂ :=
  (F i (e j) / F j (e j)) / (F i (e i) / F j (e i))

def factorAt (F : P → D → ℂ) (G : Finset P) (i : P) (e : P ↪ D) : ℂ :=
  (∑ j ∈ G, transfer F i j e) / G.card

theorem factor_deps (F : P → D → ℂ) {G : Finset P} {i : P} (hi : i ∈ G) :
    Depends G (factorAt F G i) := by
  intro e e' h
  unfold factorAt
  congr 1
  exact sum_congr rfl fun j hj => by unfold transfer; rw [h j hj, h i hi]

theorem unit_ne {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 :=
  fun eq => by simp [eq] at h

theorem ratios {a b c d : ℂ} {δ : ℝ}
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hac : ‖a-c‖ ≤ δ) (hbd : ‖b-d‖ ≤ δ) :
    ‖a/b-c/d‖ ≤ 2*δ := by
  have h := norm_add_le ((a-c)*d) (c*(d-b))
  rw [norm_mul, norm_mul, hd, hc, mul_one, one_mul, norm_sub_rev d b] at h
  rw [div_sub_div _ _ (unit_ne hb) (unit_ne hd), norm_div, norm_mul,
    hb, hd, one_mul, div_one, show a*d-b*c = (a-c)*d + c*(d-b) by ring]
  linarith

theorem factor_bound {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    {G : Finset P} {i : P} (hi : i ∈ G) {U : D → ℂ} (hu : ∀ d, ‖U d‖ = 1)
    {δ : ℝ} (hp : 0 ≤ δ)
    (ha : ∀ j ∈ G, j ≠ i → ∀ d, ‖F i d / F j d - U d‖ ≤ δ) (e : P ↪ D) :
    ‖factorAt F G i e‖ ≤ ‖∑ j ∈ G, U (e j)‖ / G.card + 2*δ := by
  have hx (j : P) (hj : j ∈ G) :
      ‖transfer F i j e - U (e j) / U (e i)‖ ≤ 2*δ := by
    by_cases hij : j = i
    · subst j
      simp only [transfer, div_self (unit_ne (hf i (e i))), div_self (unit_ne (hu (e i))),
        div_one, sub_self, norm_zero]
      positivity
    · exact ratios (by rw [norm_div, hf, hf, div_one]) (hu _) (hu _) (ha j hj hij _) (ha j hj hij _)
  have pos : (0:ℝ) < G.card := by exact_mod_cast (card_pos.mpr ⟨i, hi⟩)
  have err := (norm_sum_le G _).trans (sum_le_card_nsmul _ _ _ hx)
  rw [nsmul_eq_mul, sum_sub_distrib, ← sum_div] at err
  have main := norm_add_le ((∑ j ∈ G, transfer F i j e) - (∑ j ∈ G, U (e j)) / U (e i))
    ((∑ j ∈ G, U (e j)) / U (e i))
  rw [sub_add_cancel, norm_div, hu, div_one] at main
  rw [factorAt, norm_div, Complex.norm_natCast, div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
  linarith

variable [DecidableEq P] [Fintype P]
def term (F : P → D → ℂ) (e : P ↪ D) := ∏ i, F i (e i)

omit [DecidableEq P] in
theorem term_unit {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1) (e : P ↪ D) :
    ‖term F e‖ = 1 := by simp [term, norm_prod, hf]

theorem term_move {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (i j : P) (e : P ↪ D) :
    term F (move i j e) = term F e * transfer F i j e := by
  by_cases hij : i = j
  · subst j
    have eq : move i i e = e := by
      ext x
      change e (Equiv.swap i i x) = _
      simp
    rw [eq, transfer, div_self (unit_ne (hf i (e i))), div_one, mul_one]
  have hj : j ∈ (univ : Finset P).erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
  have eq : (∏ k ∈ (univ.erase i).erase j, F k (move i j e k)) =
      ∏ k ∈ (univ.erase i).erase j, F k (e k) := by
    apply prod_congr rfl
    intro k hk
    rw [move_fixed (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  have ej : move i j e j = e i := by
    change e (Equiv.swap i j j) = _
    simp
  have nz : ∀ k d, F k d ≠ 0 := fun k d => unit_ne (hf k d)
  unfold term transfer
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ _ hj, ← prod_erase_mul _ _ hj, eq, ej, move_pivot]
  field_simp [nz j (e j), nz i (e i), nz j (e i)]

variable [Fintype D]

/-- Swap-averaging identity against a weight on disjoint positions. -/
theorem insert_factor {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    {G R : Finset P} {i : P} (hi : i ∈ G) (hd : Disjoint G R)
    {Z : (P ↪ D) → ℂ} (hz : Depends R Z) :
    (∑ e, term F e * Z e) = ∑ e, term F e * Z e * factorAt F G i e := by
  have each (j : P) (hj : j ∈ G) :
      (∑ e, term F e * Z e * transfer F i j e) = ∑ e, term F e * Z e := by
    rw [← (move i j).sum_comp (fun e => term F e * Z e)]
    apply sum_congr rfl
    intro e _
    rw [term_move hf, hz.fixed (disjoint_left.mp hd hi) (disjoint_left.mp hd hj)]
    ring
  have hp : (G.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne'
  simp only [factorAt, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm, sum_congr rfl each, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hp]

/-- A finite check for the saving contributed by one group. The bound on U
is for the whole alphabet of tokens, with all multiplicities. -/
def Good (F : P → D → ℂ) (E G : Finset P) (i : P) (q : ℝ) : Prop :=
  i ∈ G ∧ ∃ (U : D → ℂ) (ρ θ δ : ℝ),
    (∀ d, ‖U d‖ = 1) ∧
    (∀ j ∈ G, j ≠ i → ∀ d, ‖F i d / F j d - U d‖ ≤ δ) ∧
    ‖∑ d, U d‖ + E.card ≤ ρ * Eᶜ.card ∧
    0 < θ ∧ 0 ≤ δ ∧ 1 + ((G.card:ℝ)-1) * ρ ≤ θ^2 * G.card ∧ θ + 2*δ ≤ q

theorem factor_saving {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (hs : Fintype.card P = Fintype.card D)
    {E R G : Finset P} {W : (P ↪ D) → ℝ} {i : P} {q : ℝ}
    (hfree : Eᶜ.Nonempty) (hw : Depends R W) (hn : ∀ e, 0 ≤ W e)
    (hr : R ⊆ E) (hg : G ⊆ E) (hd : Disjoint G R) (h : Good F E G i q) :
    (∑ e, W e * ‖factorAt F G i e‖) ≤ q * ∑ e, W e := by
  obtain ⟨hi, U, ρ, θ, δ, hu, hu', bound, ht, hp, ht', hq⟩ := h
  have m := sample hu (available hu hs E bound) hfree hw hn hr hg hd ⟨i,hi⟩ ht ht'
  have w : 0 ≤ ∑ e, W e := sum_nonneg fun _ _ => hn _
  apply le_trans _ (mul_le_mul_of_nonneg_right hq w)
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (factor_bound hf hi hu hp hu' e)
    (hn e)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  exact (add_le_add m le_rfl).trans_eq (by ring)


/-- Exponential saving against an arbitrary complex weight on a reserved set.
Groups may be selected after the reserved set has been fixed. -/
theorem groups {ι : Type*} {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (hs : Fintype.card P = Fintype.card D)
    {E B : Finset P} {q : ℝ} (hq : 0 ≤ q) (hfree : Eᶜ.Nonempty)
    (I : Finset ι) (G : ι → Finset P) (pivot : ι → P)
    (hg : ∀ k ∈ I, G k ⊆ E)
    (hd : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → Disjoint (G k) (G l))
    (h : ∀ k ∈ I, Good F E (G k) (pivot k) q)
    (hb : B ⊆ E) (hr : ∀ k ∈ I, Disjoint (G k) B)
    {Z : (P ↪ D) → ℂ} (hz : Depends B Z) :
    ‖∑ e, term F e * Z e‖ ≤ q^I.card * ∑ e, ‖Z e‖ := by
  classical
  induction I using Finset.induction_on generalizing B Z with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    simpa only [norm_mul, term_unit hf, one_mul] using
      norm_sum_le (univ : Finset (P ↪ D)) (fun e => term F e * Z e)
  | @insert k I hk ih =>
    have hk' := mem_insert_self k I
    have sub := subset_insert k I
    have h' := h k hk'
    let Z' := fun e => Z e * factorAt F (G k) (pivot k) e
    have dep : Depends (B ∪ G k) Z' := by
      intro e e' eq
      unfold Z'
      rw [hz e e' (fun x hx => eq x (mem_union_left _ hx)),
        factor_deps F h'.1 e e' (fun x hx => eq x (mem_union_right _ hx))]
    have d (l : ι) (hl : l ∈ I) : Disjoint (G l) (B ∪ G k) :=
      disjoint_union_right.mpr ⟨hr l (sub hl),
        hd l (sub hl) k hk' (ne_of_mem_of_not_mem hl hk)⟩
    have ind := ih (fun l hl => hg l (sub hl))
      (fun l hl m hm => hd l (sub hl) m (sub hm)) (fun l hl => h l (sub hl))
      (union_subset hb (hg k hk')) d dep
    have hz' : Depends B (fun e => ‖Z e‖) :=
      fun e e' eq => congrArg norm (hz e e' eq)
    have red := factor_saving hf hs hfree hz' (fun e => norm_nonneg _) hb (hg k hk') (hr k hk') h'
    rw [insert_factor hf h'.1 (hr k hk') hz, card_insert_of_notMem hk, pow_succ, mul_assoc]
    simp only [mul_assoc]
    refine ind.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Z', norm_mul] using red

/-- The unweighted estimate for the full permutation sum. -/
theorem unweighted {ι : Type*} {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (hs : Fintype.card P = Fintype.card D)
    {E : Finset P} {q : ℝ} (hq : 0 ≤ q) (hfree : Eᶜ.Nonempty)
    (I : Finset ι) (G : ι → Finset P) (pivot : ι → P)
    (hg : ∀ k ∈ I, G k ⊆ E)
    (hd : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → Disjoint (G k) (G l))
    (h : ∀ k ∈ I, Good F E (G k) (pivot k) q) :
    ‖∑ e : P ↪ D, ∏ i, F i (e i)‖ ≤ q^I.card * (Fintype.card P).factorial := by
  have ans := groups hf hs hq hfree I G pivot hg hd h (empty_subset _)
    (fun _ _ => disjoint_empty_right _) (Z := fun _ => 1) (fun _ _ _ => rfl)
  simpa only [term, mul_one, norm_one, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, hs, Nat.descFactorial_self] using ans

end Niceness.Audit.Joint.Perm
