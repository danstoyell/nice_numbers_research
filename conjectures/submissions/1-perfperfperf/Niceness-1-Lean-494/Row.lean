import Elimination
import Pinning

/-!
One row of simultaneous elimination. V can be the sup-norm space of all
real coordinates, W the integer lattice and H its reduction mod b.
B contains later variables. Lists allow repeated leading vectors.
-/
noncomputable section
namespace Niceness.Audit.Row
open Pivot Finset
open scoped ComplexConjugate
variable {V W H B : Type*} [NormedAddCommGroup V] [AddCommGroup W] [AddCommGroup H]
structure Term (V W H B : Type*) where
  q : Triple V
  a : ℤ → W
  f : B → H → ℂ
  small : ∀ b h, ‖f b h‖ ≤ 1

abbrev RowList (V W H B : Type*) := List (Term V W H B)
variable (ι : W →+ V) (π : W →+ H)
def Fits (S : Set ℤ) (δ : ℝ) (q : Triple V) (a : ℤ → W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ‖ι (a x - a y) - (eval q x - eval q y)‖ ≤ δ

def Valid (S : Set ℤ) (δ : ℝ) (l : RowList V W H B) : Prop :=
  ∀ i ∈ l, Fits ι S δ i.q i.a

variable {S : Set ℤ} {δ : ℝ} {q p : Triple V} {a c : ℤ → W} {l : RowList V W H B}

theorem fits_sub (ha : Fits ι S δ q a) (hc : Fits ι S δ p c) :
    Fits ι S (2*δ) (q-p) (fun z => a z - c z) := by
  intro x hx y hy
  have e := norm_sub_le (ι (a x - a y) - (eval q x - eval q y))
    (ι (c x - c y) - (eval p x - eval p y))
  have ht := e.trans (add_le_add (ha x hx y hy) (hc x hx y hy))
  simp only [eval_sub, map_sub] at ht ⊢
  rw [two_mul]
  convert ht using 2
  abel

def both (S : Set ℤ) (u v : ℤ) : Set ℤ := {z | z+u ∈ S ∧ z+v ∈ S}

theorem fits_shift (ha : Fits ι S δ q a) {T : Set ℤ} {u : ℤ}
    (ht : ∀ z ∈ T, z+u ∈ S) :
    Fits ι T δ (translate q u) (fun z => a (z+u)) := by
  intro x hx y hy
  rw [eval_translate, eval_translate, sub_sub_sub_cancel_right]
  exact ha _ (ht x hx) _ (ht y hy)

theorem pins (hl : ∀ w, ‖ι w‖ < 1 → w = 0)
    (ha : Fits ι S δ 0 a) (hδ : δ < 1) :
    ∃ m, ∀ z ∈ S, a z = m := by
  by_cases hs : S.Nonempty
  · obtain ⟨y,hy⟩ := hs
    refine ⟨a y, fun x hx => sub_eq_zero.mp (hl _ ?_)⟩
    simpa [eval] using (ha x hx y hy).trans_lt hδ
  · exact ⟨0, fun z hz => (hs ⟨z,hz⟩).elim⟩

def val (l : RowList V W H B) (z : ℤ) (b : B) (h : H) : ℂ :=
  (l.map fun i => i.f b (h + π (i.a z))).prod

omit [NormedAddCommGroup V] in
theorem small_val (l : RowList V W H B) (z : ℤ) (b : B) (h : H) :
    ‖val π l z b h‖ ≤ 1 := by
  induction l with
  | nil => simp [val]
  | cons i l ih =>
    rw [show val π (i::l) z b h = i.f b (h + π (i.a z)) * val π l z b h by simp [val], norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (i.small _ _)).trans ih

def offset (p : Triple V) (c : ℤ → W) (i : Term V W H B) : Term V W H B :=
  ⟨i.q - p, fun z => i.a z - c z, i.f, i.small⟩

def left (u : ℤ) (i : Term V W H B) : Term V W H B :=
  ⟨translate i.q u, fun z => i.a (z+u), i.f, i.small⟩

def right (u : ℤ) (i : Term V W H B) : Term V W H B :=
  ⟨translate i.q u, fun z => i.a (z+u), fun b h => conj (i.f b h),
    fun b h => by simpa using i.small b h⟩

def copy (l : RowList V W H B) (u v : ℤ) : RowList V W H B :=
  l.map (left u) ++ l.map (right v)

theorem val_copy (l : RowList V W H B) (u v z : ℤ) (b : B) (h : H) :
    val π (copy l u v) z b h = val π l (z+u) b h * conj (val π l (z+v) b h) := by
  simp [copy, val, List.prod_append, left, right, map_list_prod, Function.comp_def]

omit [AddCommGroup H] in
theorem valid_copy (hl : Valid ι S δ l) (u v : ℤ) :
    Valid ι (both S u v) δ (copy l u v) := by
  intro i hi
  simp only [copy, List.mem_append, List.mem_map] at hi
  rcases hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact fits_shift ι (hl j hj) (fun _ hz => hz.1)
  · exact fits_shift ι (hl j hj) (fun _ hz => hz.2)

theorem val_offset (p : Triple V) (c : ℤ → W) (l : RowList V W H B)
    (z : ℤ) (b : B) (h : H) :
    val π l z b (h - π (c z)) = val π (l.map (offset p c)) z b h := by
  simp only [val, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, offset, map_sub]
  congr 1
  abel

variable [DecidableEq V]

def family (l : RowList V W H B) : Finset (Triple V) :=
  (l.map Term.q).toFinset

omit [NormedAddCommGroup V] [AddCommGroup W] [AddCommGroup H] in
theorem mem_family (l : RowList V W H B) (p : Triple V) :
    p ∈ family l ↔ ∃ i ∈ l, i.q = p := by simp [family]

def live (l : RowList V W H B) : RowList V W H B := l.filter (fun i => decide (0 < degree i.q))

omit [AddCommGroup H] in
theorem valid_live (hl : Valid ι S δ l) : Valid ι S δ (live l) :=
  fun i hi => hl i (List.mem_filter.mp hi).1

omit [AddCommGroup H] [DecidableEq V] in
theorem valid_offset (hl : Valid ι S δ l) (hc : Fits ι S δ p c) :
    Valid ι S (2*δ) (l.map (offset p c)) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact fits_sub ι (hl j hj) hc

omit [AddCommGroup H] in
theorem copy_subset (l : RowList V W H B) (p : Triple V) (c : ℤ → W) (u v : ℤ) :
    family (copy (live (l.map (offset p c))) u v) ⊆ step (family l) p u v := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := (mem_family _ _).mp ht
  simp only [copy, List.mem_append, List.mem_map, live, List.mem_filter,
    decide_eq_true_eq] at hi
  rcases hi with ⟨j,⟨⟨k,hk,rfl⟩,hd⟩,rfl⟩ | ⟨j,⟨⟨k,hk,rfl⟩,hd⟩,rfl⟩
  · refine mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr
      ⟨k.q, (mem_family _ _).mpr ⟨k,hk,rfl⟩,rfl⟩), ?_⟩
    exact (translation_invariant (k.q-p) u).1.symm ▸ hd
  · refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨k.q, (mem_family _ _).mpr ⟨k,hk,rfl⟩,rfl⟩), ?_⟩
    exact (translation_invariant (k.q-p) v).1.symm ▸ hd

/-- Pinning uses the original support without inserting a new indicator. -/
theorem split (hl : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hv : Valid ι S δ l) (hδ : δ < 1) :
    ∃ C : B → H → ℂ, (∀ b h, ‖C b h‖ ≤ 1) ∧
      ∀ z ∈ S, ∀ b h, val π l z b h = C b h * val π (live l) z b h := by
  induction l with
  | nil => exact ⟨fun _ _ => 1, by simp, by simp [live, val]⟩
  | cons i l ih =>
    have hi := hv i (by simp)
    obtain ⟨C,hC,h⟩ := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
    by_cases hpos : 0 < degree i.q
    · refine ⟨C,hC,?_⟩
      intro z hz b a'
      have hx := h z hz b a'
      simp only [live, val, List.filter_cons, hpos, decide_true, ↓reduceIte,
        List.map_cons, List.prod_cons] at hx ⊢
      rw [hx]
      ring
    · have hzero : i.q = 0 := by
        have ht := (degree_le_iff i.q 0).mp (by omega)
        exact Prod.ext (ht.1 (by decide)) (Prod.ext (ht.2.1 (by decide)) (ht.2.2 (by decide)))
      rw [hzero] at hi
      obtain ⟨m,hm⟩ := pins ι hl hi hδ
      refine ⟨fun b h => i.f b (h + π m) * C b h, ?_, ?_⟩
      · intro b h
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (i.small _ _)).trans (hC _ _)
      intro z hz b a'
      have hx := h z hz b a'
      simp only [live, val, List.filter_cons, hpos, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.prod_cons, hm z hz] at hx ⊢
      rw [hx]
      ring

end Niceness.Audit.Row
