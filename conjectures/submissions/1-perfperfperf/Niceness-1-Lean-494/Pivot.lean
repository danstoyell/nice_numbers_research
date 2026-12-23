import NicenessConjectures.Lemmas

/-!
# One vector-valued PET step

Ignore the constant coefficient and store a polynomial as its cubic,
quadratic and linear coefficients. Degrees are formal, even in a group
with torsion. The counts below are counts of distinct leading vectors.
-/

namespace Niceness.Audit.Pivot

abbrev Triple (V : Type*) := V × V × V

variable {V : Type*} [AddCommGroup V]

def coeff (p : Triple V) (j : ℕ) : V :=
  if j = 3 then p.1 else if j = 2 then p.2.1 else if j = 1 then p.2.2 else 0

theorem coeff_sub (p q : Triple V) (j : ℕ) :
    coeff (p - q) j = coeff p j - coeff q j := by
  unfold coeff
  split_ifs <;> simp

def eval (p : Triple V) (z : ℤ) : V :=
  (z ^ 3) • p.1 + (z ^ 2) • p.2.1 + z • p.2.2

def translate (p : Triple V) (h : ℤ) : Triple V :=
  (p.1, p.2.1 + (3 * h) • p.1,
    p.2.2 + (2 * h) • p.2.1 + (3 * h ^ 2) • p.1)

/-- Translation modulo its new constant term. -/
theorem eval_translate (p : Triple V) (h z : ℤ) :
    eval (translate p h) z = eval p (z + h) - eval p h := by
  simp only [eval, translate]
  module

theorem eval_sub (q p : Triple V) (z : ℤ) : eval (q - p) z = eval q z - eval p z := by
  simp only [eval, Prod.fst_sub, Prod.snd_sub]
  module

variable [DecidableEq V]

def degree (p : Triple V) : ℕ :=
  if p.1 = 0 then
    if p.2.1 = 0 then
      if p.2.2 = 0 then 0 else 1
    else 2
  else 3

theorem degree_le_three (p : Triple V) : degree p ≤ 3 := by
  unfold degree
  split_ifs <;> decide

theorem degree_le_iff (p : Triple V) (j : ℕ) :
    degree p ≤ j ↔ (j < 3 → p.1 = 0) ∧ (j < 2 → p.2.1 = 0) ∧ (j < 1 → p.2.2 = 0) := by
  by_cases h₃ : p.1 = 0 <;> by_cases h₂ : p.2.1 = 0 <;> by_cases h₁ : p.2.2 = 0 <;>
    simp [degree, h₃, h₂, h₁] <;> omega

theorem coeff_zero_of_degree_lt {p : Triple V} {j : ℕ} (h : degree p < j) :
    coeff p j = 0 := by
  have hle := (degree_le_iff p (degree p)).mp le_rfl
  unfold coeff
  split_ifs with h₃ h₂ h₁
  · exact hle.1 (by omega)
  · exact hle.2.1 (by omega)
  · exact hle.2.2 (by omega)
  · rfl

theorem leading_ne_zero {p : Triple V} (hp : 0 < degree p) : coeff p (degree p) ≠ 0 := by
  by_cases h₃ : p.1 = 0 <;> by_cases h₂ : p.2.1 = 0 <;> by_cases h₁ : p.2.2 = 0 <;>
    simp [degree, coeff, h₃, h₂, h₁] at hp ⊢

theorem degree_add_le {p q : Triple V} {j : ℕ} (hp : degree p ≤ j) (hq : degree q ≤ j) :
    degree (p + q) ≤ j := by
  rw [degree_le_iff] at hp hq ⊢
  exact ⟨fun h => by simp [hp.1 h, hq.1 h],
    fun h => by simp [hp.2.1 h, hq.2.1 h],
    fun h => by simp [hp.2.2 h, hq.2.2 h]⟩

/-- Both the degree and the leading vector are unchanged by translation. -/
theorem translation_invariant (p : Triple V) (h : ℤ) :
    degree (translate p h) = degree p ∧
      coeff (translate p h) (degree p) = coeff p (degree p) := by
  by_cases h₃ : p.1 = 0 <;> by_cases h₂ : p.2.1 = 0 <;> by_cases h₁ : p.2.2 = 0 <;>
    simp [degree, coeff, translate, h₃, h₂, h₁]

/-- At a positive degree `j` these are exactly the distinct nonzero leading
vectors at that degree. Equal coefficients at different degrees are separate. -/
def leads (S : Finset (Triple V)) (j : ℕ) : Finset V :=
  (S.filter (fun q => degree q = j)).image (fun q => coeff q j)

def count (S : Finset (Triple V)) (j : ℕ) : ℕ := (leads S j).card

theorem count_le_card (S : Finset (Triple V)) (j : ℕ) : count S j ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem mem_leads {S : Finset (Triple V)} {j : ℕ} {v : V} :
    v ∈ leads S j ↔ ∃ q ∈ S, degree q = j ∧ coeff q j = v := by
  simp only [leads, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- The actual Cauchy step with two shifts and all constant entries removed. -/
def step (S : Finset (Triple V)) (p : Triple V) (u v : ℤ) : Finset (Triple V) :=
  ((S.image (fun q => translate (q - p) u)) ∪
    (S.image (fun q => translate (q - p) v))).filter (fun t => 0 < degree t)

theorem step_card_le (S : Finset (Triple V)) (p : Triple V) (u v : ℤ) :
    (step S p u v).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le Finset.card_image_le))

variable {S T : Finset (Triple V)} {p : Triple V} {u v : ℤ}

/-- Allow omitted copies as well. Their omission can only reduce counts. -/
theorem count_after_step_le (hstep : T ⊆ step S p u v) {n : ℕ} (hn : S.card ≤ n)
    (j : ℕ) : count T j ≤ 2 * n :=
  (count_le_card T j).trans ((Finset.card_le_card hstep).trans
    ((step_card_le S p u v).trans (Nat.mul_le_mul_left 2 hn)))

private theorem lift_lead (hstep : T ⊆ step S p u v)
    {j : ℕ} {w : V} (hw : w ∈ leads T j) :
    ∃ q ∈ S, degree (q - p) = j ∧ coeff (q - p) j = w := by
  obtain ⟨t, ht, hdeg, hc⟩ := mem_leads.mp hw
  have hmem := (Finset.mem_filter.mp (hstep ht)).1
  have hlift : ∃ q ∈ S, ∃ h : ℤ, translate (q - p) h = t := by
    rcases Finset.mem_union.mp hmem with hu | hv
    · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hu
      exact ⟨q, hq, u, he⟩
    · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hv
      exact ⟨q, hq, v, he⟩
  obtain ⟨q, hq, h, rfl⟩ := hlift
  obtain ⟨hd, hlead⟩ := translation_invariant (q - p) h
  have he := hd.symm.trans hdeg
  rw [he] at hlead
  exact ⟨q, hq, he, hlead.symm.trans hc⟩

/-- No new leading vectors can appear at degrees strictly above the pivot. -/
theorem leads_above_subset (hstep : T ⊆ step S p u v) {j : ℕ} (hj : degree p < j) :
    leads T j ⊆ leads S j := by
  intro w hw
  obtain ⟨q, hq, hdeg, hc⟩ := lift_lead hstep hw
  have hle : degree q ≤ j := by simpa using degree_add_le hdeg.le hj.le
  have hne : coeff (q - p) j ≠ 0 := by
    rw [← hdeg]
    exact leading_ne_zero (by omega)
  rw [coeff_sub, coeff_zero_of_degree_lt hj, sub_zero] at hne hc
  have he : degree q = j :=
    hle.eq_or_lt.resolve_right (fun h => hne (coeff_zero_of_degree_lt h))
  exact mem_leads.mpr ⟨q, hq, he, hc⟩

/-- The zero pivot implements initial clearing of constants. -/
theorem clearing_le (hstep : T ⊆ step S 0 u v) {j : ℕ} (hj : 0 < j) :
    count T j ≤ count S j := by
  apply Finset.card_le_card
  exact leads_above_subset hstep (by simpa [degree] using hj)

/-- The pivot has positive degree and the list contains no constants or
lower-degree entries. This is the minimum-degree condition after clearing. -/
def Minimal (S : Finset (Triple V)) (p : Triple V) : Prop :=
  p ∈ S ∧ 0 < degree p ∧ ∀ q ∈ S, degree p ≤ degree q

theorem exists_minimal (hs : S.Nonempty) (hpos : ∀ q ∈ S, 0 < degree q) :
    ∃ p, Minimal S p := by
  obtain ⟨p, hp, hm⟩ := Finset.exists_min_image S degree hs
  exact ⟨p, hp, hpos p hp, hm⟩

theorem positive_after_step (hstep : T ⊆ step S p u v) : ∀ q ∈ T, 0 < degree q :=
  fun _ hq => (Finset.mem_filter.mp (hstep hq)).2

/-- At the pivot degree, erase its leading vector first. Translating all
remaining leading vectors by the same amount cannot increase cardinality. -/
theorem leads_at_subset (hp : Minimal S p) (hstep : T ⊆ step S p u v) :
    leads T (degree p) ⊆ ((leads S (degree p)).erase (coeff p (degree p))).image
      (fun w => w - coeff p (degree p)) := by
  intro w hw
  obtain ⟨q, hq, hdeg, hc⟩ := lift_lead hstep hw
  have hle : degree q ≤ degree p := by
    simpa using degree_add_le hdeg.le (le_refl (degree p))
  have he := le_antisymm hle (hp.2.2 q hq)
  have hne : coeff q (degree p) ≠ coeff p (degree p) := by
    intro heq
    have hnonzero := leading_ne_zero (p := q - p) (hdeg.symm ▸ hp.2.1)
    rw [hdeg, coeff_sub, heq, sub_self] at hnonzero
    exact hnonzero rfl
  refine Finset.mem_image.mpr ⟨coeff q (degree p), Finset.mem_erase.mpr
    ⟨hne, mem_leads.mpr ⟨q, hq, he, rfl⟩⟩, ?_⟩
  rwa [coeff_sub] at hc

theorem count_at_lt (hp : Minimal S p) (hstep : T ⊆ step S p u v) :
    count T (degree p) < count S (degree p) := by
  have hmem : coeff p (degree p) ∈ leads S (degree p) :=
    mem_leads.mpr ⟨p, hp.1, rfl, rfl⟩
  exact ((Finset.card_le_card (leads_at_subset hp hstep)).trans Finset.card_image_le).trans_lt
    (Finset.card_erase_lt_of_mem hmem)

/-- Strict lexicographic descent, in the order cubic, quadratic, linear. -/
theorem strict_descent (hp : Minimal S p) (hstep : T ⊆ step S p u v) :
    count T 3 < count S 3 ∨ count T 3 = count S 3 ∧
      (count T 2 < count S 2 ∨ count T 2 = count S 2 ∧ count T 1 < count S 1) := by
  have strict := count_at_lt hp hstep
  have high (j : ℕ) (hj : degree p < j) : count T j ≤ count S j :=
    Finset.card_le_card (leads_above_subset hstep hj)
  have hpos := hp.2.1
  have hle := degree_le_three p
  interval_cases degree p
  · have h₃ := high 3 (by omega)
    have h₂ := high 2 (by omega)
    omega
  · have h₃ := high 3 (by omega)
    omega
  · exact Or.inl strict

end Niceness.Audit.Pivot
