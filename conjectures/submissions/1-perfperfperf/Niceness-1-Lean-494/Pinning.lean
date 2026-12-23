import NicenessConjectures.Lemmas

/-!
# Pinning integer shifts on a cutoff support

A real linear combination can be constant while its floored version varies.
Here each leaf separately stays in a short interval of fractional parts.
The intervals may differ among leaves. Their widths are measured in the
real line, so the hypothesis excludes an arc crossing the integer boundary.
-/

namespace Niceness.Audit

/-- An integer linear combination of floors agrees at two points if the
real combinations agree and the total possible fractional error is below one. -/
theorem pin_floor_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (x y : ι → ℝ)
    {η : ℝ} (hclose : ∀ i ∈ s, |Int.fract (x i) - Int.fract (y i)| ≤ η)
    (heq : (∑ i ∈ s, (c i : ℝ) * x i) = ∑ i ∈ s, (c i : ℝ) * y i)
    (hsmall : η * (∑ i ∈ s, |(c i : ℝ)|) < 1) :
    (∑ i ∈ s, c i * ⌊x i⌋) = ∑ i ∈ s, c i * ⌊y i⌋ := by
  have split_sum (w : ι → ℝ) :
      ((∑ i ∈ s, c i * ⌊w i⌋ : ℤ) : ℝ) =
        (∑ i ∈ s, (c i : ℝ) * w i) - ∑ i ∈ s, (c i : ℝ) * Int.fract (w i) := by
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul, Int.fract]
    ring
  let d : ℤ := (∑ i ∈ s, c i * ⌊x i⌋) - ∑ i ∈ s, c i * ⌊y i⌋
  have hlt : |(d : ℝ)| < 1 := by
    have cancel (a b r : ℝ) : (a - b) - (a - r) = r - b := by ring
    unfold d
    rw [Int.cast_sub, split_sum, split_sum, heq, cancel, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_lt hsmall
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_sub, abs_mul, abs_sub_comm, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hclose i hi) (abs_nonneg _)
  have hpair : -1 < d ∧ d < 1 := by exact_mod_cast abs_lt.mp hlt
  exact sub_eq_zero.mp (show d = 0 by omega)

/-- A leaf selects an input and its shift. Each binary node takes a difference
of two expressions evaluated at independently translated arguments. Taking the
same shift on both sides includes the common translation in a PET step. -/
inductive ShiftExpr (ι : Type*) where
  | input (i : ι) (t : ℤ)
  | diff (left : ShiftExpr ι) (h : ℤ) (right : ShiftExpr ι) (k : ℤ)

namespace ShiftExpr

variable {ι : Type*}

/-- The same tree acts on the real inputs or on their integer floors. -/
def eval {R : Type*} [Sub R] (P : ι → ℤ → R) : ShiftExpr ι → ℤ → R
  | .input i t, z => P i (z + t)
  | .diff a h b k, z => eval P a (z + h) - eval P b (z + k)

def depth : ShiftExpr ι → ℕ
  | .input _ _ => 0
  | .diff a _ b _ => max a.depth b.depth + 1

/-- Expand with inherited shift and coefficient. Each output triple records
the signed coefficient, input index and cumulative shift of one occurrence. -/
def expand : ShiftExpr ι → ℤ → ℤ → List (ℤ × ι × ℤ)
  | .input i t, r, c => [(c, i, r + t)]
  | .diff a h b k, r, c => a.expand (r + h) c ++ b.expand (r + k) (-c)

def leaves (e : ShiftExpr ι) := e.expand 0 1

abbrev Index (e : ShiftExpr ι) := Fin e.leaves.length

def coeff (e : ShiftExpr ι) (j : e.Index) : ℤ := (e.leaves.get j).1

def arg {R : Type*} (e : ShiftExpr ι) (P : ι → ℤ → R) (z : ℤ) (j : e.Index) : R :=
  P (e.leaves.get j).2.1 (z + (e.leaves.get j).2.2)

private theorem sum_get_map {A R : Type*} [AddCommMonoid R] (l : List A) (f : A → R) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f)

private theorem expand_eval {R : Type*} [CommRing R] (e : ShiftExpr ι)
    (P : ι → ℤ → R) (z r c : ℤ) :
    ((e.expand r c).map fun w => (w.1 : R) * P w.2.1 (z + w.2.2)).sum =
      (c : R) * e.eval P (z + r) := by
  induction e generalizing r c with
  | input i t => simp [expand, eval, add_assoc]
  | diff a h b k iha ihb =>
    rw [expand, List.map_append, List.sum_append, iha, ihb, eval, Int.cast_neg]
    simp only [add_assoc]
    ring

/-- The leaf coefficients give the actual linear form evaluated by the tree. -/
theorem eval_eq_sum {R : Type*} [CommRing R] (e : ShiftExpr ι)
    (P : ι → ℤ → R) (z : ℤ) :
    e.eval P z = ∑ j : e.Index, (e.coeff j : R) * e.arg P z j := by
  have h := sum_get_map e.leaves (fun w => (w.1 : R) * P w.2.1 (z + w.2.2))
  change e.eval P z = ∑ j : Fin e.leaves.length,
    ((e.leaves.get j).1 : R) * P (e.leaves.get j).2.1 (z + (e.leaves.get j).2.2)
  rw [h, leaves, expand_eval]
  simp

private theorem expand_mass (e : ShiftExpr ι) (r c : ℤ) :
    ((e.expand r c).map fun w => |(w.1 : ℝ)|).sum ≤ 2 ^ e.depth * |(c : ℝ)| := by
  induction e generalizing r c with
  | input i t => simp [expand, depth]
  | diff a h b k iha ihb =>
    rw [expand, List.map_append, List.sum_append, depth]
    refine (add_le_add (iha (r + h) c) (ihb (r + k) (-c))).trans ?_
    rw [Int.cast_neg, abs_neg, ← add_mul, pow_succ]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [mul_two]
    exact add_le_add (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
      (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))

/-- The bound counts repeated occurrences separately, before cancellation. -/
theorem coeff_mass_le (e : ShiftExpr ι) (D : ℕ) (hd : e.depth ≤ D) :
    (∑ j : e.Index, |(e.coeff j : ℝ)|) ≤ 2 ^ D := by
  have h := sum_get_map e.leaves (fun w => |(w.1 : ℝ)|)
  change (∑ j : Fin e.leaves.length, |((e.leaves.get j).1 : ℝ)|) ≤ 2 ^ D
  rw [h, leaves]
  refine (expand_mass e 0 1).trans ?_
  simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hd)

/-- Pinning at two points requires control only on the translated leaves
which actually occur in this expression. -/
theorem pin_floors (e : ShiftExpr ι) (D : ℕ) (hd : e.depth ≤ D)
    (P : ι → ℤ → ℝ) (z z' : ℤ) {η : ℝ} (hη : 0 ≤ η) (hsmall : η * 2 ^ D < 1)
    (hclose : ∀ j : e.Index,
      |Int.fract (e.arg P z j) - Int.fract (e.arg P z' j)| ≤ η)
    (heq : e.eval P z = e.eval P z') :
    e.eval (fun i t => ⌊P i t⌋) z = e.eval (fun i t => ⌊P i t⌋) z' := by
  rw [eval_eq_sum, eval_eq_sum] at heq ⊢
  have h := pin_floor_sum Finset.univ e.coeff (e.arg P z) (e.arg P z')
    (fun j _ => hclose j) heq
    ((mul_le_mul_of_nonneg_left (e.coeff_mass_le D hd) hη).trans_lt hsmall)
  simpa only [Int.cast_id, arg] using h

/-- A real expression constant on a support gives one integer translation
there, even when each occurrence uses a different cutoff interval. -/
theorem pin_on_support (e : ShiftExpr ι) (D : ℕ) (hd : e.depth ≤ D)
    (P : ι → ℤ → ℝ) (S : Set ℤ) {η : ℝ} (hη : 0 ≤ η) (hsmall : η * 2 ^ D < 1)
    (hpatch : ∀ j : e.Index, ∃ u : ℝ, ∀ z ∈ S,
      Int.fract (e.arg P z j) ∈ Set.Icc u (u + η))
    (hconst : ∃ r : ℝ, ∀ z ∈ S, e.eval P z = r) :
    ∃ m : ℤ, ∀ z ∈ S, e.eval (fun i t => ⌊P i t⌋) z = m := by
  by_cases hs : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hs
    obtain ⟨r, hr⟩ := hconst
    refine ⟨e.eval (fun i t => ⌊P i t⌋) z₀, ?_⟩
    intro z hz
    refine e.pin_floors D hd P z z₀ hη hsmall ?_ ((hr z hz).trans (hr z₀ hz₀).symm)
    intro j
    obtain ⟨u, hu⟩ := hpatch j
    obtain ⟨ha, hb⟩ := hu z hz
    obtain ⟨hc, he⟩ := hu z₀ hz₀
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · exact ⟨0, fun z hz => (hs ⟨z, hz⟩).elim⟩

end ShiftExpr
end Niceness.Audit
