import Pivot
import Depth

/-!
# Uniform depth of the row elimination

A run records any finite prefix of the pivot operations, with its endpoint.
Each pivot and pair of shifts may depend on the preceding operations. The
bound also applies when some translated copies are absent or coincide.
-/

namespace Niceness.Audit.Elimination

open Pivot

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- Pivots after the initial clearing. The zero-length prefix is permitted
at every state, so a bound on runs controls unfinished prefixes as well. -/
inductive Run : Finset (Triple V) → Finset (Triple V) → ℕ → Prop where
  | stop (S : Finset (Triple V)) : Run S S 0
  | more {S T U : Finset (Triple V)} {p : Triple V} {u v : ℤ} {k : ℕ}
      (hp : Minimal S p) (hstep : T ⊆ step S p u v) (tail : Run T U k) :
      Run S U (k + 1)

variable {S T U : Finset (Triple V)} {u v : ℤ} {n k : ℕ}

private theorem next_card {p : Triple V} (hs : S.card ≤ n) (ht : T ⊆ step S p u v) :
    T.card ≤ 2 * n :=
  (Finset.card_le_card ht).trans ((step_card_le S p u v).trans (Nat.mul_le_mul_left 2 hs))

/-- Concrete polynomial families give a decreasing chain of count triples.
The branching cap doubles at every step. -/
theorem run_chain (hr : Run S U k) (hs : S.card ≤ n) :
    Depth.Chain (count S 3) (count S 2) (count S 1) n k := by
  induction hr generalizing n with
  | stop S => exact Depth.Chain.stop _ _ _ _
  | more hp ht _ ih =>
    exact Depth.Chain.more (strict_descent hp ht)
      (count_after_step_le ht hs 3) (count_after_step_le ht hs 2)
      (count_after_step_le ht hs 1) (ih (next_card hs ht))

/-- One initial clearing and any subsequent pivot run have uniformly bounded
length. The only parameter in the bound is the original family size cap. -/
theorem uniform_depth (hs : S.card ≤ n) (hc : T ⊆ step S 0 u v) (hr : Run T U k) :
    1 + k ≤ Depth.perRow n :=
  Depth.perRow_spec n (count T 3) (count T 2) (count T 1) k
    (count_after_step_le hc hs 3) (count_after_step_le hc hs 2)
    (count_after_step_le hc hs 1) (run_chain hr (next_card hs hc))

theorem run_positive (hr : Run S U k) (hs : ∀ q ∈ S, 0 < degree q) :
    ∀ q ∈ U, 0 < degree q := by
  induction hr with
  | stop S => exact hs
  | more _ ht _ ih => exact ih (positive_after_step ht)

theorem run_extend (hr : Run S U k) {p : Triple V} (hp : Minimal U p) (a b : ℤ) :
    Run S (step U p a b) (k + 1) := by
  induction hr with
  | stop S => exact Run.more hp (Finset.Subset.refl _) (Run.stop _)
  | more hq ht _ ih => exact Run.more hq ht (ih hp)

/-- If the entire budget has been used, nothing can remain. Otherwise
the positive-degree family would admit one more pivot. -/
theorem empty_at_bound (hs : S.card ≤ n) (hc : T ⊆ step S 0 u v) (hr : Run T U k)
    (hfull : Depth.perRow n ≤ 1 + k) : U = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := exists_minimal (Finset.nonempty_iff_ne_empty.mpr hne)
    (run_positive hr (positive_after_step hc))
  have := uniform_depth hs hc (run_extend hr hp 0 0)
  omega

/-- A completed run exists, including for an empty starting row. -/
theorem exists_complete (hs : S.card ≤ n) (hc : T ⊆ step S 0 u v) :
    ∃ k, Run T ∅ k ∧ 1 + k ≤ Depth.perRow n := by
  classical
  let A := (Finset.range (Depth.perRow n + 1)).filter (fun j => ∃ W, Run T W j)
  have ha : A.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), T, Run.stop T⟩⟩
  obtain ⟨U, hr⟩ := (Finset.mem_filter.mp (A.max'_mem ha)).2
  have hb := uniform_depth hs hc hr
  refine ⟨A.max' ha, ?_, hb⟩
  suffices U = ∅ by simpa [this] using hr
  by_contra hne
  obtain ⟨p, hp⟩ := exists_minimal (Finset.nonempty_iff_ne_empty.mpr hne)
    (run_positive hr (positive_after_step hc))
  have hm : A.max' ha + 1 ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, run_extend hr hp 0 0⟩
  exact (Nat.not_succ_le_self _) (A.le_max' _ hm)

/-! ## Later rows

Before its own elimination a row only receives translated copies. Model this
separately from pivot steps so that constants need not be removed yet.
-/

def duplicate (S : Finset (Triple V)) (a b : ℤ) : Finset (Triple V) :=
  S.image (fun p => translate p a) ∪ S.image (fun p => translate p b)

theorem duplicate_card_le (S : Finset (Triple V)) (a b : ℤ) :
    (duplicate S a b).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

/-- A later row starts with one vector polynomial, irrespective of the
number of coordinates, and is copied at every preceding direction. -/
inductive Copies : ℕ → Finset (Triple V) → Prop where
  | start (p : Triple V) : Copies 0 {p}
  | more {S T : Finset (Triple V)} {d : ℕ} {a b : ℤ}
      (prev : Copies d S) (ht : T ⊆ duplicate S a b) : Copies (d + 1) T

theorem copies_card {d : ℕ} (h : Copies d S) : S.card ≤ 2 ^ d := by
  induction h with
  | start p => simp
  | more _ ht ih =>
    rw [pow_succ, mul_comm]
    exact (Finset.card_le_card ht).trans
      ((duplicate_card_le _ _ _).trans (Nat.mul_le_mul_left 2 ih))

variable {d r : ℕ}

/-- Charge a row against the predetermined budget. Monotonicity of the
noncomputable choice of `perRow` is unnecessary. -/
theorem next_row_bound (hd : d ≤ Depth.totalDirections r) (hcopy : Copies d S)
    (hc : T ⊆ step S 0 u v) (hr : Run T U k) :
    1 + k ≤ Depth.perRow (2 ^ Depth.totalDirections r) :=
  uniform_depth ((copies_card hcopy).trans (Nat.pow_le_pow_right (by decide) hd)) hc hr

/-- Earlier rows are complete. Each new row may have acquired any of the
translate families possible in the number of directions used so far. -/
inductive Rows (V : Type*) [AddCommGroup V] [DecidableEq V] : ℕ → ℕ → Prop where
  | start : Rows V 0 0
  | more {r d k : ℕ} {S T : Finset (Triple V)} {u v : ℤ}
      (prev : Rows V r d) (hcopy : Copies d S)
      (hc : T ⊆ step S 0 u v) (hr : Run T ∅ k) :
      Rows V (r + 1) (d + (1 + k))

/-- The unpadded direction count is bounded uniformly in all coefficients,
shifts, choices of pivot, and the dimension of the coefficient group. -/
theorem total_depth (h : Rows V r d) : d ≤ Depth.totalDirections r := by
  induction h with
  | start => simp [Depth.totalDirections]
  | more _ hcopy hc hr ih =>
    rw [Depth.totalDirections]
    exact Nat.add_le_add ih (next_row_bound ih hcopy hc hr)

/-- A completed row can be padded to the exact prescribed depth before
copying the remaining rows, even if it terminated early. -/
theorem pad_row (hcopy : Copies (Depth.totalDirections r) S)
    (hc : T ⊆ step S 0 u v) (hr : Run T ∅ k) :
    ∃ padding : ℕ, Depth.totalDirections r + (1 + k) + padding =
      Depth.totalDirections (r + 1) := by
  have hb := next_row_bound (r := r) le_rfl hcopy hc hr
  rw [Depth.totalDirections]
  exact ⟨Depth.perRow (2 ^ Depth.totalDirections r) - (1 + k), by omega⟩

/-- The fixed width in Section 7 meets the strict inequality needed by
the floor-pinning argument at every depth up to the full padded depth. -/
theorem cutoff_small (hd : d ≤ Depth.totalDirections r) :
    (1 / (2 : ℝ) ^ (Depth.totalDirections r + 3)) * 2 ^ d < 1 := by
  rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end Niceness.Audit.Elimination
