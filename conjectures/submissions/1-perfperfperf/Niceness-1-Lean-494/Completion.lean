import Mathlib

/-!
# Counting completions by distinguishable tokens

The digit type is arbitrary and finite. No bound on label multiplicities
is required. The core position type can be a sum of two finite intervals.
-/

noncomputable section
namespace Niceness.Audit.Completion

open Finset Fintype

variable {ι E T P : Type*}

/-- Assign each exterior position a different token bearing its digit. -/
abbrev Injections (d : T → ι) (B : E → ι) :=
  {e : E ↪ T // (fun a => d (e a)) = B}

private def combine {d : T → ι} {B : E → ι}
    (f : ∀ i, {a // B a = i} ↪ {t // d t = i}) (a : E) : T :=
  (f (B a) ⟨a, rfl⟩).1

private lemma combine_eq {d : T → ι} {B : E → ι}
    (f : ∀ i, {a // B a = i} ↪ {t // d t = i}) (a : E) {i : ι} (h : B a = i) :
    combine f a = (f i ⟨a, h⟩).1 := by subst i; rfl

/-- Distinct tokens of different digits are disjoint automatically. -/
def injectionEquiv (d : T → ι) (B : E → ι) :
    Injections d B ≃ (∀ i, {a // B a = i} ↪ {t // d t = i}) where
  toFun e i :=
    ⟨fun a => ⟨e.1 a.1, (congrFun e.2 a.1).trans a.2⟩, by
      intro a b h
      exact Subtype.ext (e.1.injective (congrArg Subtype.val h))⟩
  invFun f :=
    ⟨⟨combine f, by
        intro a b h
        have key (x : E) : d (combine f x) = B x := (f (B x) ⟨x, rfl⟩).2
        have hab : B a = B b := (key a).symm.trans ((congrArg d h).trans (key b))
        rw [combine_eq f a hab, combine_eq f b (rfl : B b = B b)] at h
        exact congrArg Subtype.val ((f (B b)).injective (Subtype.ext h))⟩,
      funext fun a => (f (B a) ⟨a, rfl⟩).2⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro a
    rfl
  right_inv f := by
    funext i
    apply Function.Embedding.ext
    intro a
    exact Subtype.ext (combine_eq f a.1 a.2)

variable [Fintype ι] [DecidableEq ι] [Fintype E] [Fintype T] [Fintype P]

/-- The number of positions carrying digit i. -/
def freq (B : E → ι) (i : ι) : ℕ :=
  Fintype.card {a // B a = i}

theorem sum_freq (B : E → ι) : ∑ i, freq B i = Fintype.card E := by
  simpa only [Fintype.card_sigma, freq] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv B)

/-- The product of factorials of all target multiplicities. -/
def D (ν : ι → ℕ) : ℕ := ∏ i, (ν i).factorial

/-- The exterior injection count as a product of falling factorials. -/
def Z (ν h : ι → ℕ) : ℕ := ∏ i, (ν i).descFactorial (h i)

theorem card_injections (d : T → ι) (B : E → ι) :
    Nat.card (Injections d B) = Z (freq d) (freq B) := by
  classical
  rw [Nat.card_congr (injectionEquiv d B), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  simp only [Z, freq, Fintype.card_embedding_eq]

/-- Canonical inventory, with a separate copy number on every token. -/
abbrev Tokens (ν : ι → ℕ) := Σ i, Fin (ν i)

def label (ν : ι → ℕ) (x : Tokens ν) : ι := x.1

theorem freq_label (ν : ι → ℕ) : freq (label ν) = ν := by
  funext i
  let e : {x // label ν x = i} ≃ Fin (ν i) :=
    { toFun := fun x => Fin.cast (congrArg ν x.2) x.1.2
      invFun := fun j => ⟨⟨i,j⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨k,j⟩,h⟩
        change k = i at h
        subst k
        rfl
      right_inv := by intro j; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- An inventory of the right total size gives exactly D assignments
for each admissible digit string and none for the others. -/
theorem full_injections (d : T → ι) (w : P → ι)
    (size : Fintype.card T = Fintype.card P) :
    Nat.card (Injections d w) = if freq w = freq d then D (freq d) else 0 := by
  rw [card_injections]
  split_ifs with hw
  · simp only [hw, Z, D, Nat.descFactorial_self]
  · have excess : ∃ i, freq d i < freq w i := by
      by_contra! h
      have he := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := freq w) (g := freq d) (fun i _ => h i)).mp
        (by rw [sum_freq, sum_freq, size])
      exact hw (funext fun i => he i (Finset.mem_univ i))
    obtain ⟨i, hi⟩ := excess
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_of_lt hi)

variable [DecidableEq P]

/-- Completions are the actual digit functions on the core, counted once
each, satisfying the exact target counts after the exterior is included. -/
def completions (P : Type*) [Fintype P] [DecidableEq P] (ν h : ι → ℕ) :
    Finset (P → ι) :=
  Finset.univ.filter fun w => ∀ i, h i + freq w i = ν i

private theorem excess_zero (P : Type*) [Fintype P] [DecidableEq P]
    {ν h : ι → ℕ} (bad : ¬ ∀ i, h i ≤ ν i) :
    completions P ν h = ∅ ∧ Z ν h = 0 := by
  push Not at bad
  obtain ⟨i, hi⟩ := bad
  refine ⟨?_, Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_of_lt hi)⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have eq := (Finset.mem_filter.mp hw).2 i
  omega

omit [DecidableEq ι] in
private theorem split_D {ν h : ι → ℕ} (fit : ∀ i, h i ≤ ν i) :
    D ν = Z ν h * D (ν - h) := by
  rw [mul_comm]
  unfold D Z
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Nat.factorial_mul_descFactorial (fit i)).symm

/-- Weighted version of the permutation count for arbitrary core tests. -/
theorem sum_token_orders {R : Type*} [AddCommMonoid R] [DecidableEq T]
    (d : T → ι) (size : Fintype.card T = Fintype.card P)
    (F : (P → ι) → R) :
    (∑ e : P ↪ T, F (fun a => d (e a))) =
      D (freq d) • ∑ w : P → ι, if freq w = freq d then F w else 0 := by
  classical
  let read : (P ↪ T) → (P → ι) := fun e a => d (e a)
  rw [← Fintype.sum_fiberwise read, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have coeff : Fintype.card {e : P ↪ T // read e = w} =
      if freq w = freq d then D (freq d) else 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact full_injections d w size
  have eq (e : {e : P ↪ T // read e = w}) : F (fun a => d (e.1 a)) = F w :=
    congrArg F e.2
  simp only [eq, Finset.sum_const, Finset.card_univ, coeff]
  split <;> simp

omit [DecidableEq P] in
/-- The labels left for the core after consuming h tokens of each label. -/
private theorem residual_size {ν h : ι → ℕ} (fit : ∀ i, h i ≤ ν i)
    (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P) :
    Fintype.card (Tokens (ν - h)) = Fintype.card P := by
  rw [← sum_freq (label (ν - h)), freq_label]
  have e : ∑ i, ν i = (∑ i, h i) + ∑ i, (ν - h) i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.add_sub_of_le (fit i)).symm
  exact Nat.add_left_cancel (e.symm.trans size)

/-- The exact weighted completion identity. It applies, for example, to
a Fourier character of two ordered words and to an arbitrary exterior.
When a digit is overused, both sides vanish. -/
theorem weighted_completion {R : Type*} [AddCommMonoid R]
    (ν h : ι → ℕ) (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P)
    (F : (P → ι) → R) :
    D ν • (∑ w ∈ completions P ν h, F w) =
      Z ν h • ∑ e : P ↪ Tokens (ν - h), F (fun a => label (ν - h) (e a)) := by
  by_cases fit : ∀ i, h i ≤ ν i
  · have ht := sum_token_orders (label (ν - h)) (residual_size fit size) F
    rw [freq_label] at ht
    rw [ht, split_D fit, mul_smul, completions, Finset.sum_filter]
    have cond (w : P → ι) : (∀ i, h i + freq w i = ν i) ↔ freq w = ν - h := by
      rw [funext_iff]
      apply forall_congr'
      intro i
      have := fit i
      simp only [Pi.sub_apply]
      omega
    simp only [cond]
  · obtain ⟨none, zero⟩ := excess_zero P fit
    simp [none, zero]

/-- D times the number of distinct core completions is Z times m factorial. -/
theorem completion_count (P : Type*) [Fintype P] [DecidableEq P] (ν h : ι → ℕ)
    (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P) :
    D ν * (completions P ν h).card = Z ν h * (Fintype.card P).factorial := by
  by_cases fit : ∀ i, h i ≤ ν i
  · have eq := weighted_completion ν h size (fun _ : P → ι => (1 : ℕ))
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_embedding_eq, residual_size fit size, Nat.descFactorial_self] using eq
  · obtain ⟨none, zero⟩ := excess_zero P fit
    simp [none, zero]

/-- With an actual token labelling and actual exterior, Z is the cardinality
of the set of matching injections, including in the infeasible case. -/
theorem completion_count_injections (P : Type*) [Fintype P] [DecidableEq P]
    (d : T → ι) (B : E → ι)
    (size : Fintype.card T = Fintype.card E + Fintype.card P) :
    D (freq d) * (completions P (freq d) (freq B)).card =
      Nat.card (Injections d B) * (Fintype.card P).factorial := by
  rw [card_injections]
  exact completion_count P _ _ (by rw [sum_freq, sum_freq, size])


omit [DecidableEq ι] in
/-- The ordinary target has one assignment to the token labels. -/
theorem D_ordinary : D (fun _ : ι => 1) = 1 := by simp [D]

/-- Each of the two doubled labels contributes a factor of two. -/
theorem D_level_one {ν : ι → ℕ} {i j : ι} (hne : i ≠ j) (hi : ν i = 2)
    (hj : ν j = 2) (other : ∀ k, k ≠ i → k ≠ j → ν k ≤ 1) :
    D ν = 4 := by
  have eq : ∏ k ∈ ({i,j} : Finset ι), (ν k).factorial = D ν := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have := other k hk.1 hk.2
    rcases (show ν k = 0 ∨ ν k = 1 by omega) with h|h <;> simp [h]
  rw [← eq, Finset.prod_pair hne, hi, hj]
  decide

omit [DecidableEq ι] in
/-- In particular, even an exterior that uses both copies of both doubled
labels permits at most four assignments in the level-one case. -/
theorem Z_le_D (ν h : ι → ℕ) : Z ν h ≤ D ν := by
  by_cases fit : ∀ i, h i ≤ ν i
  · rw [split_D fit]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  · push Not at fit
    obtain ⟨i, hi⟩ := fit
    have eq : Z ν h = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_of_lt hi)
    rw [eq]
    exact Nat.zero_le _

/-- Summing the injection count over all exterior strings is the number
of unrestricted assignments of distinct tokens to the exterior. -/
theorem sum_Z (E : Type*) [Fintype E] [DecidableEq E] (d : T → ι) :
    (∑ B : E → ι, Z (freq d) (freq B)) =
      (Fintype.card T).descFactorial (Fintype.card E) := by
  classical
  let read : (E ↪ T) → (E → ι) := fun e a => d (e a)
  calc
    _ = ∑ B : E → ι, Nat.card {e : E ↪ T // read e = B} :=
      Finset.sum_congr rfl fun B _ => (card_injections d B).symm
    _ = Nat.card (E ↪ T) := by
      rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv read)]
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]


/-- Every completion has the prescribed digit sum. The group may be
the integers modulo b minus one, in which every place value equals one. -/
theorem digit_sum {G : Type*} [AddCommMonoid G] (v : ι → G)
    {ν h : ι → ℕ} {w : P → ι} (hw : w ∈ completions P ν h) :
    (∑ i, h i • v i) + (∑ a, v (w a)) = ∑ i, ν i • v i := by
  have hsum : ∑ a, v (w a) = ∑ i, freq w i • v i := by
    rw [← Fintype.sum_fiberwise w]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he (a : {a // w a = i}) : v (w a.1) = v i := congrArg v a.2
    simp only [he, Finset.sum_const, Finset.card_univ, freq]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, (Finset.mem_filter.mp hw).2 i]

/-- Diagonal evaluation and reduction of the error to the remaining
token orders. The common place-value contribution can be any function of
the difference of the two digit sums. No estimate on the error is used. -/
theorem diagonal_split {G R : Type*} [AddCommGroup G] [AddCommMonoid R]
    (ν h : ι → ℕ) (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P)
    (v : ι → G) (y : G)
    (compatible : (∑ i, h i • v i) + y = ∑ i, ν i • v i)
    (diagonal : G → R) (rest : (P → ι) → R) :
    D ν • (∑ w ∈ completions P ν h, (diagonal (y - ∑ a, v (w a)) + rest w)) =
      (Z ν h * (Fintype.card P).factorial) • diagonal 0 +
      Z ν h • ∑ e : P ↪ Tokens (ν - h), rest (fun a => label (ν - h) (e a)) := by
  have eq : (∑ w ∈ completions P ν h, diagonal (y - ∑ a, v (w a))) =
      (completions P ν h).card • diagonal 0 := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    have he := add_left_cancel ((digit_sum v hw).trans compatible.symm)
    rw [he, sub_self]
  rw [Finset.sum_add_distrib, eq, smul_add, ← mul_smul, completion_count P ν h size,
    weighted_completion ν h size rest]

/-- Finite error transfer from the off-diagonal permutation sums to the
weighted indicator of the target. Both sides precede division by b^m.
The input bound on the off-diagonal sums is explicit. -/
theorem projection_error {G Θ : Type*} [AddCommGroup G] [Fintype Θ]
    (ν h : ι → ℕ) (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P)
    (v : ι → G) (y : G)
    (compatible : (∑ i, h i • v i) + y = ∑ i, ν i • v i)
    (diagonal : G → ℂ) (K : Θ → (P → ι) → ℂ) (δ : ℝ)
    (off : (∑ θ, ‖∑ e : P ↪ Tokens (ν - h),
      K θ (fun a => label (ν - h) (e a))‖) ≤ (Fintype.card P).factorial * δ) :
    ‖D ν • (∑ w ∈ completions P ν h,
      (diagonal (y - ∑ a, v (w a)) + ∑ θ, K θ w)) -
      (Z ν h * (Fintype.card P).factorial) • diagonal 0‖ ≤
      (Z ν h : ℝ) * (Fintype.card P).factorial * δ := by
  rw [diagonal_split ν h size v y compatible diagonal (fun w => ∑ θ, K θ w),
    add_sub_cancel_left, Finset.sum_comm, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans off) (by positivity)


/-! ## The simultaneous digit-sum frequencies

A position can belong to either word. Its exponent in that word is
given by pos, so the same exponent can occur in both words. -/

/-- The sum of the two integers represented by the core positions. -/
def value {b : ℕ} (pos : P → ℕ) (w : P → Fin b) : ℕ :=
  ∑ a, b ^ pos a * (w a).val

/-- The sum of the inventory labels, reduced modulo b minus one. -/
def digitSum {b : ℕ} (ν : Fin b → ℕ) : ZMod (b - 1) :=
  ∑ i, ν i • (i.val : ZMod (b - 1))

omit [DecidableEq P] in
theorem value_mod {b : ℕ} (hb : 1 ≤ b) (pos : P → ℕ) (w : P → Fin b) :
    (value pos w : ZMod (b - 1)) = ∑ a, ((w a).val : ZMod (b - 1)) := by
  have he : (b : ZMod (b - 1)) = 1 := by
    calc
      _ = ((b - 1 : ℕ) : ZMod (b - 1)) + 1 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hb]
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  simp only [value, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, he, one_pow, one_mul]

/-- Sum of all common digit-sum characters on the two words. -/
def commonPhase {q : ℕ} [NeZero q] (t : ZMod q) : ℂ :=
  ∑ i : ZMod q, ZMod.stdAddChar (t * i)

theorem commonPhase_eval {q : ℕ} [NeZero q] (t : ZMod q) :
    commonPhase t = if t = 0 then (q : ℂ) else 0 := by
  unfold commonPhase
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- The unnormalized main term per token order, including incompatible
classes. On a compatible class this is exactly b minus one. -/
def diagonalValue {b : ℕ} (ν h : Fin b → ℕ) (y : ℕ) : ℂ :=
  if digitSum h + (y : ZMod (b - 1)) = digitSum ν then ((b - 1 : ℕ) : ℂ) else 0

/-- Evaluation on arbitrary actual word sum y and arbitrary exterior
counts h. The only estimate assumed here is the displayed off-diagonal
bound. The diagonal is evaluated by character orthogonality. -/
theorem projected_zmod {b : ℕ} [NeZero (b - 1)] {Θ : Type*} [Fintype Θ]
    (ν h : Fin b → ℕ) (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P)
    (pos : P → ℕ) (y : ℕ) (K : Θ → (P → Fin b) → ℂ) (δ : ℝ)
    (off : (∑ θ, ‖∑ e : P ↪ Tokens (ν - h),
      K θ (fun a => label (ν - h) (e a))‖) ≤ (Fintype.card P).factorial * δ) :
    ‖D ν • (∑ w ∈ completions P ν h,
        (commonPhase ((y : ZMod (b - 1)) - (value pos w : ZMod (b - 1))) + ∑ θ, K θ w)) -
      (Z ν h * (Fintype.card P).factorial) • diagonalValue ν h y‖ ≤
      (Z ν h : ℝ) * (Fintype.card P).factorial * δ := by
  have hb : 1 ≤ b := by have := NeZero.ne (b - 1); omega
  let v : Fin b → ZMod (b - 1) := fun i => i.val
  let γ := digitSum ν - digitSum h
  let diag : ZMod (b - 1) → ℂ := fun x => commonPhase (((y : ZMod (b - 1)) - γ) + x)
  have compat : (∑ i, h i • v i) + γ = ∑ i, ν i • v i := by
    change digitSum h + (digitSum ν - digitSum h) = digitSum ν
    abel
  have eq (w : P → Fin b) : diag (γ - ∑ a, v (w a)) =
      commonPhase ((y : ZMod (b - 1)) - (value pos w : ZMod (b - 1))) := by
    unfold diag
    rw [value_mod hb pos w]
    apply congrArg commonPhase
    unfold v
    abel
  have dz : diag 0 = diagonalValue ν h y := by
    unfold diag diagonalValue
    simp only [add_zero, commonPhase_eval, sub_eq_zero]
    have iff : (y : ZMod (b - 1)) = γ ↔
        digitSum h + (y : ZMod (b - 1)) = digitSum ν := by
      unfold γ
      rw [eq_sub_iff_add_eq, add_comm (y : ZMod (b - 1))]
    simp only [iff]
  have ht := projection_error ν h size v γ compat diag K δ off
  simp only [eq, dz] at ht
  exact ht

/-- The pointwise estimate after uniform normalization on all b^m words,
with the multiplicity factor D retained on the indicator. -/
theorem projected_normalized {b : ℕ} [NeZero (b - 1)] {Θ : Type*} [Fintype Θ]
    (ν h : Fin b → ℕ) (size : ∑ i, ν i = (∑ i, h i) + Fintype.card P)
    (pos : P → ℕ) (y : ℕ) (K : Θ → (P → Fin b) → ℂ) (δ : ℝ)
    (off : (∑ θ, ‖∑ e : P ↪ Tokens (ν - h),
      K θ (fun a => label (ν - h) (e a))‖) ≤ (Fintype.card P).factorial * δ) :
    ‖(D ν • (∑ w ∈ completions P ν h,
        (commonPhase ((y : ZMod (b - 1)) - (value pos w : ZMod (b - 1))) + ∑ θ, K θ w))) /
        (b : ℂ) ^ Fintype.card P -
      ((Z ν h * (Fintype.card P).factorial) • diagonalValue ν h y) /
        (b : ℂ) ^ Fintype.card P‖ ≤
      (Z ν h : ℝ) * (Fintype.card P).factorial * δ / (b : ℝ) ^ Fintype.card P := by
  rw [← sub_div, norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (projected_zmod ν h size pos y K δ off) (by positivity)

end Niceness.Audit.Completion

#print axioms Niceness.Audit.Completion.weighted_completion
#print axioms Niceness.Audit.Completion.completion_count_injections
#print axioms Niceness.Audit.Completion.projection_error
#print axioms Niceness.Audit.Completion.projected_normalized

