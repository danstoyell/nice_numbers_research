import Mathlib

/-!
# Exterior assignments, Section 13

A token is an individual object. Distinct tokens may have equal labels.
A list of length r of distinct tokens is an embedding of Fin r. Real
weights on such lists allow arbitrary multiplicities and restrictions.
We count the compatible signs for every pair of lists, pass to weighted
sums and compute the expectation for a uniform suffix.
-/

noncomputable section
namespace Niceness.Audit.Exterior
open Finset

variable {T : Type*} {r m : ℕ}

/-- The individual tokens specified by an assignment. -/
def used (e : Fin r ↪ T) : Finset T := univ.map e

@[simp] theorem card_used (e : Fin r ↪ T) : (used e).card = r := by
  simp [used]

variable [Fintype T] [DecidableEq T]

/-- The positives P must contain A and avoid B. This is an interval
of subsets, empty when A and B share an individual token. -/
theorem prescribed_signs (A B : Finset T) (x y : ℝ) :
    (2:ℝ)^(A.card+B.card) *
      (∑ P : Finset T, (if A ⊆ P then x else 0) * (if P ⊆ Bᶜ then y else 0)) =
    (2:ℝ)^(Fintype.card T) * (if Disjoint A B then x*y else 0) := by
  have eq : (∑ P : Finset T, (if A ⊆ P then x else 0) *
      (if P ⊆ Bᶜ then y else 0)) = ∑ _P ∈ Icc A Bᶜ, x*y := by
    calc
      _ = ∑ P : Finset T, if P ∈ Icc A Bᶜ then x*y else 0 := by
        apply sum_congr rfl
        intro P _
        by_cases ha : A ⊆ P <;> by_cases hb : P ⊆ Bᶜ <;> simp [ha, hb]
      _ = _ := by
        rw [← sum_filter, show univ.filter (fun P : Finset T => P ∈ Icc A Bᶜ) = Icc A Bᶜ by ext; simp]
  rw [eq, sum_const, nsmul_eq_mul]
  by_cases h : Disjoint A B
  · have hab : A ⊆ Bᶜ := le_compl_iff_disjoint_right.mpr h
    have hc := card_le_card hab
    rw [card_compl] at hc
    have hb := card_le_univ B
    rw [ite_eq_left h, card_Icc_finset hab, card_compl, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, ← pow_add, show A.card+B.card+(Fintype.card T-B.card-A.card)
        = Fintype.card T by omega]
  · have hn : ¬ A ≤ Bᶜ := mt le_compl_iff_disjoint_right.mp h
    simp [Icc_eq_empty hn, h]

/-- Positive and negative restrictions of a weighted list count. -/
def pos (x : (Fin r ↪ T) → ℝ) (P : Finset T) : ℝ :=
  ∑ e, if used e ⊆ P then x e else 0

def neg (y : (Fin m ↪ T) → ℝ) (P : Finset T) : ℝ :=
  ∑ f, if P ⊆ (used f)ᶜ then y f else 0

/-- Sum over assignments with no shared token between the two lists. -/
def joint (x : (Fin r ↪ T) → ℝ) (y : (Fin m ↪ T) → ℝ) : ℝ :=
  ∑ e, ∑ f, if Disjoint (used e) (used f) then x e * y f else 0

/-- Unnormalized sign identity. The two lists may have any lengths. -/
theorem weighted_signs (x : (Fin r ↪ T) → ℝ) (y : (Fin m ↪ T) → ℝ) :
    (2:ℝ)^(r+m) * (∑ P : Finset T, pos x P * neg y P) =
    (2:ℝ)^(Fintype.card T) * joint x y := by
  unfold pos neg joint
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← Finset.mul_sum]
  simpa only [card_used] using prescribed_signs (used e) (used f) (x e) (y f)

/-- The admissible suffix lists are the embeddings into the unused tokens. -/
def disjointSuffix (e : Fin r ↪ T) (m : ℕ) :
    {f : Fin m ↪ T // Disjoint (used e) (used f)} ≃ (Fin m ↪ ↥((used e)ᶜ)) where
  toFun f := ⟨fun i => ⟨f.1 i, subset_compl_iff_disjoint_left.mpr f.2 <|
    mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩,
    fun _ _ h => f.1.injective (congrArg Subtype.val h)⟩
  invFun f := ⟨f.trans (Function.Embedding.subtype (· ∈ (used e)ᶜ)), by
    apply subset_compl_iff_disjoint_left.mp
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact (f i).2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

theorem suffix_count (e : Fin r ↪ T) (m : ℕ) :
    #{f : Fin m ↪ T | Disjoint (used e) (used f)} =
    (Fintype.card T - r).descFactorial m := by
  rw [← Fintype.card_subtype, Fintype.card_congr (disjointSuffix e m),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_compl, card_used]

/-- Arbitrary token labels, possibly repeated. -/
def matching {D : Type*} [DecidableEq D] (lab : T → D)
    (w : Fin m → D) (f : Fin m ↪ T) : ℝ :=
  if lab ∘ f = w then 1 else 0

/-- Restrict an assignment on both blocks to each of the two blocks. -/
def blocks (e : (Fin r ⊕ Fin m) ↪ T) : (Fin r ↪ T) × (Fin m ↪ T) :=
  (Function.Embedding.inl.trans e, Function.Embedding.inr.trans e)

/-- The disjoint-pair sum is exactly a sum over full injections. -/
theorem joint_eq (x : (Fin r ↪ T) → ℝ) (y : (Fin m ↪ T) → ℝ) :
    joint x y = ∑ e : (Fin r ⊕ Fin m) ↪ T, x (blocks e).1 * y (blocks e).2 := by
  let splitE := blocks (T := T) (r := r) (m := m)
  have hi : Function.Injective splitE := by
    intro a b h
    ext i
    cases i with
    | inl i => exact congrArg (fun p => p.1 i) h
    | inr i => exact congrArg (fun p => p.2 i) h
  unfold joint
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_of_injective splitE hi
  · rintro ⟨a, b⟩ hn
    have hh : ¬Disjoint (used a) (used b) := by
      intro hd
      have hne : ∀ i j, a i ≠ b j := by
        intro i j h
        exact Finset.disjoint_left.mp hd (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
          (mem_map.mpr ⟨j, mem_univ _, h.symm⟩)
      exact hn ⟨⟨Sum.elim a b, a.injective.sumElim b.injective hne⟩, rfl⟩
    simp [hh]
  · intro e
    have hd : Disjoint (used (splitE e).1) (used (splitE e).2) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨j, _, hij⟩ := mem_map.mp hb
      have bad : Sum.inr j = (Sum.inl i : Fin r ⊕ Fin m) := e.injective hij
      contradiction
    exact (ite_eq_left hd).symm

/-- For matching indicators the quantity recovered by the sign average
is the cardinality of the set of all label-respecting injections. -/
theorem joint_matching {D : Type*} [DecidableEq D] (lab : T → D)
    (u : Fin r → D) (v : Fin m → D) :
    joint (matching lab u) (matching lab v) =
      (#{e : (Fin r ⊕ Fin m) ↪ T | lab ∘ e = Sum.elim u v} : ℝ) := by
  rw [joint_eq, ← sum_boole]
  apply sum_congr rfl
  intro e _
  have h : lab ∘ e = Sum.elim u v ↔
      lab ∘ (blocks e).1 = u ∧ lab ∘ (blocks e).2 = v := by
    constructor
    · intro he
      exact ⟨funext fun i => congrFun he (Sum.inl i), funext fun i => congrFun he (Sum.inr i)⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      cases i with
      | inl i => exact congrFun h₁ i
      | inr i => exact congrFun h₂ i
  by_cases h₁ : lab ∘ (blocks e).1 = u <;> by_cases h₂ : lab ∘ (blocks e).2 = v <;>
    simp [matching, h, h₁, h₂]

/-- The signs are averaged uniformly over all choices of the positive
token set. This version directly counts injections into labelled tokens. -/
theorem matching_signs {D : Type*} [DecidableEq D] (lab : T → D)
    (u : Fin r → D) (v : Fin m → D) :
    (∑ P : Finset T, pos (matching lab u) P * neg (matching lab v) P) /
      Fintype.card (Finset T) =
    (#{e : (Fin r ⊕ Fin m) ↪ T | lab ∘ e = Sum.elim u v} : ℝ) / (2:ℝ)^(r+m) := by
  rw [← joint_matching, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm, weighted_signs, mul_comm]

/-- For each disjoint pair there is exactly one matching suffix word. -/
theorem sum_completions {D : Type*} [Fintype D] [DecidableEq D]
    (x : (Fin r ↪ T) → ℝ) (lab : T → D) (m : ℕ) :
    (∑ w : Fin m → D, joint x (matching lab w)) =
      ((Fintype.card T-r).descFactorial m : ℝ) * ∑ e, x e := by
  unfold joint matching
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  calc
    _ = ∑ f : Fin m ↪ T, if Disjoint (used e) (used f) then x e else 0 := by
      apply sum_congr rfl
      intro f _
      by_cases h : Disjoint (used e) (used f)
      · simp [h]
      · simp [h]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, suffix_count]

/-- The block comparison can be tested one sign configuration at a time.
The finite weights μ can be signed. In particular they can be the
difference of the actual and projected word distributions. -/
theorem sign_transfer {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (x : Ω → (Fin r ↪ T) → ℝ) (y : Ω → (Fin m ↪ T) → ℝ) (δ : ℝ)
    (estimate : ∀ P : Finset T,
      |∑ a, μ a * (pos (x a) P / 4) * (neg (y a) P / 4)| ≤ δ) :
    |∑ a, μ a * joint (x a) (y a)| ≤ (2:ℝ)^(r+m) * (16 * δ) := by
  let W := fun P : Finset T => ∑ a, μ a * (pos (x a) P / 4) * (neg (y a) P / 4)
  have heq : (2:ℝ)^(Fintype.card T) * (∑ a, μ a * joint (x a) (y a)) =
      (2:ℝ)^(r+m) * 16 * ∑ P, W P := by
    unfold W
    rw [sum_comm (f := fun (P : Finset T) (a : Ω) =>
      μ a * (pos (x a) P / 4) * (neg (y a) P / 4)), mul_sum, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_left_comm, ← weighted_signs, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl (fun P _ => by ring)
  have hw : |∑ P, W P| ≤ (2:ℝ)^(Fintype.card T) * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_card_nsmul univ (fun P => |W P|) δ (fun P _ => estimate P)
    simpa only [card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] using h
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^(Fintype.card T) by positivity)).mp
  conv_lhs => lhs; rw [← abs_of_pos (show 0 < (2:ℝ)^(Fintype.card T) by positivity)]
  rw [← abs_mul, heq, abs_mul, abs_of_pos (show 0 < (2:ℝ)^(r+m) * 16 by positivity)]
  calc
    _ ≤ (2:ℝ)^(r+m)*16 * ((2:ℝ)^(Fintype.card T) * δ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- Independent prediction for n individual digit positions. -/
def mass (s b n : ℕ) : ℝ := (s.descFactorial n : ℝ) / (b:ℝ)^n

theorem mass_add (s b k t : ℕ) :
    mass s b (k+t) = mass s b k * mass (s-k) b t := by
  have h := Nat.descFactorial_mul_descFactorial (n := s) (k := k)
    (m := k+t) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at h
  unfold mass
  rw [pow_add, ← h, Nat.cast_mul, div_mul_div_comm, mul_comm (↑((s-k).descFactorial t) : ℝ)]

theorem mass_pos {s b n : ℕ} (hb : 0 < b) (h : n ≤ s) : 0 < mass s b n := by
  have hn : 0 < s.descFactorial n := Nat.pos_of_ne_zero
    (mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr h))
  unfold mass
  positivity

/-- Uniform completion of the last m digits multiplies a weighted prefix
count by the ratio of independent predictions, even with repeated labels. -/
theorem completion_ratio {D : Type*} [Fintype D] [DecidableEq D]
    (x : (Fin r ↪ T) → ℝ) (lab : T → D) (m : ℕ)
    (hb : 0 < Fintype.card D) (hr : r ≤ Fintype.card T) :
    (∑ w : Fin m → D, joint x (matching lab w)) / Fintype.card (Fin m → D) =
      (∑ e, x e) * (mass (Fintype.card T) (Fintype.card D) (r+m) /
        mass (Fintype.card T) (Fintype.card D) r) := by
  rw [sum_completions, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    mass_add, mul_div_cancel_left₀ _ (mass_pos hb hr).ne', mass]
  ring

/-- In the half-free regime the independent prediction is at least
2^(-n). No asymptotics are needed for this bound. -/
theorem mass_half {s b n : ℕ} (hb : 0 < b) (room : b+2*n ≤ 2*s) :
    (1:ℝ) ≤ 2^n * mass s b n := by
  have h : b^n ≤ 2^n * s.descFactorial n := by
    calc
      _ ≤ (2 * (s+1-n))^n := Nat.pow_le_pow_left (by omega) _
      _ = 2^n * (s+1-n)^n := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  rw [mass, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h

/-- Normalize one comparison step. Here k positions are retained and
t are averaged out. For k+t=2d the factor on the right is 16·16^d. -/
theorem ratio_step {s b k t : ℕ} {p q δ : ℝ}
    (hb : 0 < b) (room : b+2*(k+t) ≤ 2*s)
    (step : |p - q * mass (s-k) b t| ≤ (2:ℝ)^(k+t) * 16 * δ) :
    |p / mass s b (k+t) - q / mass s b k| ≤ 16 * (4:ℝ)^(k+t) * δ := by
  have hi : 0 < mass s b (k+t) := mass_pos hb (by omega)
  have hk : 0 < mass s b k := mass_pos hb (by omega)
  have eq : p / mass s b (k+t) - q / mass s b k =
      (p - q * mass (s-k) b t) / mass s b (k+t) := by
    rw [sub_div]
    congr 1
    apply (div_eq_div_iff hk.ne' hi.ne').mpr
    rw [mass_add]
    ring
  rw [eq, abs_div, abs_of_pos hi, div_le_iff₀ hi]
  calc
    _ ≤ (2:ℝ)^(k+t) * 16 * δ := step
    _ ≤ (2:ℝ)^(k+t) * 16 * δ * (2^(k+t) * mass s b (k+t)) :=
      le_mul_of_one_le_right ((abs_nonneg _).trans step) (mass_half hb room)
    _ = _ := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]
      ring

/-- A strictly decreasing sequence of comparison depths never pays
more than the sum of all single-step errors above the cutoff. -/
theorem iterate_steps (p err : ℕ → ℝ) (cut : ℕ) (nn : ∀ d, 0 ≤ err d)
    (d : ℕ) (hd : cut ≤ d)
    (step : ∀ i, cut < i → i ≤ d → ∃ j, cut ≤ j ∧ j < i ∧ |p i - p j| ≤ err i) :
    |p d - p cut| ≤ ∑ i ∈ Ioc cut d, err i := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : d = cut
    · simp [h]
    obtain ⟨j, hj, hjd, hstep⟩ := step d (by omega) le_rfl
    have hnot : d ∉ Ioc cut j := by simp only [mem_Ioc]; omega
    calc
      _ ≤ |p d-p j| + |p j-p cut| := abs_sub_le _ _ _
      _ ≤ err d + ∑ i ∈ Ioc cut j, err i := add_le_add hstep (ih j hjd hj (fun i hc hi => step i hc (by omega)))
      _ = ∑ i ∈ insert d (Ioc cut j), err i := (sum_insert hnot).symm
      _ ≤ ∑ i ∈ Ioc cut d, err i := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nn i)
        intro i hi
        simp only [mem_insert, mem_Ioc] at hi ⊢
        omega

/-- The recurrence in pair depths with its actual numerical losses.
Only the raw, unnormalized comparison above the cutoff is assumed. -/
theorem comparison_to_cutoff {b s cut d : ℕ} (p δ : ℕ → ℝ)
    (hb : 0 < b) (hd : cut ≤ d) (room : b + 4*d ≤ 2*s)
    (nn : ∀ i, 0 ≤ δ i)
    (step : ∀ i, cut < i → i ≤ d → ∃ j, cut ≤ j ∧ j < i ∧
      |p i - p j * mass (s-2*j) b (2*(i-j))| ≤ (4:ℝ)^i * 16 * δ i) :
    |p d / mass s b (2*d) - p cut / mass s b (2*cut)| ≤
    ∑ i ∈ Ioc cut d, 16 * (16:ℝ)^i * δ i := by
  refine iterate_steps (fun i => p i / mass s b (2*i)) (fun i => 16 * (16:ℝ)^i * δ i)
    cut (fun i => mul_nonneg (by positivity) (nn i)) d hd ?_
  intro i hc hi
  obtain ⟨j, hj, hji, hs⟩ := step i hc hi
  refine ⟨j, hj, hji, ?_⟩
  have idn : 2*j+2*(i-j) = 2*i := by omega
  have h := ratio_step (k := 2*j) (t := 2*(i-j)) (s := s) (p := p i) (q := p j)
    (δ := δ i) hb (by omega) (by rw [idn, pow_mul]; norm_num; exact hs)
  rw [idn, pow_mul] at h
  norm_num at h
  exact h

end Niceness.Audit.Exterior

