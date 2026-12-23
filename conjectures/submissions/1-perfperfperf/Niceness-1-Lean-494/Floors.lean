import NicenessConjectures.Lemmas

/-!
# Local floor cancellation in Section 7

The directions can have either sign, repeat, or vanish. Only the fractional
parts on the vertices of this particular cube have to lie in one interval.
No condition is imposed at points between the vertices.
-/

namespace Niceness.Audit

/-- The alternating sum on the cube with base point `z` and increments `hs`.
The all-shifted vertex has positive sign. -/
def cornerDiff {A : Type*} [Sub A] (f : ℤ → A) : List ℤ → ℤ → A
  | [], z => f z
  | h :: hs, z => cornerDiff f hs (z + h) - cornerDiff f hs z

/-- A predicate holds at all vertices, including the base point. -/
def cornerAll (q : ℤ → Prop) : List ℤ → ℤ → Prop
  | [], z => q z
  | h :: hs, z => cornerAll q hs (z + h) ∧ cornerAll q hs z

/-- There are `2 ^ hs.length` summands of each sign. -/
theorem cornerDiff_bound (g : ℤ → ℝ) (u v : ℝ) (hs : List ℤ) (h z : ℤ)
    (loc : cornerAll (fun t => g t ∈ Set.Icc u v) (h :: hs) z) :
    |cornerDiff g (h :: hs) z| ≤ 2 ^ hs.length * (v - u) := by
  induction hs generalizing h z with
  | nil =>
    change (u ≤ g (z + h) ∧ g (z + h) ≤ v) ∧ (u ≤ g z ∧ g z ≤ v) at loc
    simp only [cornerDiff, List.length_nil, pow_zero, one_mul]
    exact abs_sub_le_iff.mpr
      ⟨sub_le_sub loc.1.2 loc.2.1, sub_le_sub loc.2.2 loc.1.1⟩
  | cons k ks ih =>
    rw [cornerAll] at loc
    rw [cornerDiff]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (ih k (z + h) loc.1) (ih k z loc.2)).trans_eq ?_
    rw [List.length_cons, pow_succ]
    ring

theorem cornerDiff_floor_cast (f : ℤ → ℝ) (hs : List ℤ) (z : ℤ) :
    ((cornerDiff (fun t => ⌊f t⌋) hs z : ℤ) : ℝ) =
      cornerDiff f hs z - cornerDiff (fun t => Int.fract (f t)) hs z := by
  induction hs generalizing z with
  | nil =>
    simp only [cornerDiff, Int.fract]
    ring
  | cons h hs ih =>
    simp only [cornerDiff, Int.cast_sub, ih]
    ring

/-- An integer of absolute value strictly less than one vanishes. Applying
this to the alternating sum gives a criterion in any positive dimension. -/
theorem cornerDiff_floor_of_zero (f : ℤ → ℝ) (hs : List ℤ) (h z : ℤ) {u v : ℝ}
    (hw : 2 ^ hs.length * (v - u) < 1)
    (hzero : cornerDiff f (h :: hs) z = 0)
    (loc : cornerAll (fun t => Int.fract (f t) ∈ Set.Icc u v) (h :: hs) z) :
    cornerDiff (fun t => ⌊f t⌋) (h :: hs) z = 0 := by
  have hlt : |((cornerDiff (fun t => ⌊f t⌋) (h :: hs) z : ℤ) : ℝ)| < 1 := by
    rw [cornerDiff_floor_cast, hzero, zero_sub, abs_neg]
    exact (cornerDiff_bound _ u v hs h z loc).trans_lt hw
  have hpair : -1 < cornerDiff (fun t => ⌊f t⌋) (h :: hs) z ∧
      cornerDiff (fun t => ⌊f t⌋) (h :: hs) z < 1 := by
    exact_mod_cast abs_lt.mp hlt
  omega

open Polynomial

/-- Fourth differences vanish over the reals before applying the floor. -/
theorem cornerDiff_four_polynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (i j k l z : ℤ) : cornerDiff (fun t => p.eval (t : ℝ)) [i, j, k, l] z = 0 := by
  have expand (t : ℤ) : p.eval (t : ℝ) =
      p.coeff 0 + p.coeff 1 * t + p.coeff 2 * (t : ℝ) ^ 2 + p.coeff 3 * (t : ℝ) ^ 3 := by
    rw [eval_eq_sum_range' (show p.natDegree < 4 by omega)]
    simp [Finset.sum_range_succ]
  have second (t : ℤ) : cornerDiff (fun n => p.eval (n : ℝ)) [k, l] t =
      2 * p.coeff 2 * k * l + 3 * p.coeff 3 * k * l * (2 * (t : ℝ) + k + l) := by
    simp only [cornerDiff, expand]
    simp only [Int.cast_add]
    ring
  have third (t : ℤ) : cornerDiff (fun n => p.eval (n : ℝ)) [j, k, l] t =
      6 * p.coeff 3 * j * k * l := by
    rw [cornerDiff, second, second, Int.cast_add]
    ring
  rw [cornerDiff, third, third, sub_self]

/-- The ordinary cutoff in Section 7 has width less than `1/32`.
In fact any common closed interval of width strictly below `1/8` works,
even in higher dimensions, by applying the estimate on four-faces. -/
theorem cornerDiff_floor_polynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (hs : List ℤ) (hlen : 4 ≤ hs.length) (z : ℤ) {u v : ℝ}
    (hw : v - u < 1 / 8)
    (loc : cornerAll (fun t => Int.fract (p.eval (t : ℝ)) ∈ Set.Icc u v) hs z) :
    cornerDiff (fun t => ⌊p.eval (t : ℝ)⌋) hs z = 0 := by
  induction hs generalizing z with
  | nil => simp at hlen
  | cons i hs ih =>
    by_cases htail : 4 ≤ hs.length
    · rw [cornerAll] at loc
      rw [cornerDiff, ih htail (z + i) loc.1, ih htail z loc.2, sub_self]
    · have hlen' : hs.length = 3 := by
        rw [List.length_cons] at hlen
        omega
      obtain ⟨j, k, l, rfl⟩ := List.length_eq_three.mp hlen'
      refine cornerDiff_floor_of_zero _ [j, k, l] i z ?_
        (cornerDiff_four_polynomial p hp i j k l z) loc
      norm_num
      linarith

/-- Specialization to the integer quotient before taking the digit modulo
`b`. The offset `x` can already include any shifts from earlier directions. -/
theorem cornerDiff_power_quotient (x step : ℤ) (a b i : ℕ) (ha : a ≤ 3)
    (hs : List ℤ) (hlen : 4 ≤ hs.length) (z : ℤ) {u v : ℝ}
    (hw : v - u < 1 / 8)
    (loc : cornerAll (fun t => Int.fract
      ((((x + step * t) ^ a : ℤ) : ℝ) / ((b ^ i : ℕ) : ℝ)) ∈ Set.Icc u v) hs z) :
    cornerDiff (fun t => (x + step * t) ^ a / ((b ^ i : ℕ) : ℤ)) hs z = 0 := by
  let q : Polynomial ℝ := C (x : ℝ) + C (step : ℝ) * X
  let p := q ^ a * C (((b ^ i : ℕ) : ℝ)⁻¹)
  have hq : q.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hp : p.natDegree ≤ 3 := by
    apply (natDegree_mul_C_le _ _).trans
    exact (natDegree_pow_le_of_le a hq).trans (by simpa using ha)
  have heval (t : ℤ) : p.eval (t : ℝ) =
      (((x + step * t) ^ a : ℤ) : ℝ) / ((b ^ i : ℕ) : ℝ) := by
    simp [p, q, div_eq_mul_inv]
  have hloc : cornerAll (fun t => Int.fract (p.eval (t : ℝ)) ∈ Set.Icc u v) hs z := by
    simp only [heval]
    exact loc
  have h := cornerDiff_floor_polynomial p hp hs hlen z hw hloc
  simpa only [heval, Int.floor_div_natCast, Int.floor_intCast] using h

theorem cornerAll_sublist {q : ℤ → Prop} {ks hs : List ℤ} (sub : ks.Sublist hs)
    {z : ℤ} (loc : cornerAll q hs z) : cornerAll q ks z := by
  induction sub generalizing z with
  | slnil => exact loc
  | cons _ _ ih =>
    rw [cornerAll] at loc
    exact ih loc.2
  | cons_cons _ _ ih =>
    rw [cornerAll] at loc ⊢
    exact ⟨ih loc.1, ih loc.2⟩

/-- Inversion of the alternating sums. Sublists count subsets of direction
indices with multiplicity, so equal increments do not require special cases. -/
theorem cornerDiff_reconstruct (f : ℤ → ℤ) (hs : List ℤ) (z : ℤ) :
    (hs.sublists'.map fun ks => cornerDiff f ks z).sum = f (z + hs.sum) := by
  induction hs generalizing z with
  | nil => simp [cornerDiff]
  | cons h hs ih =>
    have cancel (a b : ℤ) : a + (b - a) = b := by omega
    rw [List.sublists'_cons, List.map_append, List.map_map, List.sum_append,
      ← List.sum_map_add]
    simp only [Function.comp_apply, cornerDiff, cancel, ih, List.sum_cons, add_assoc]

/-- The multilinear expansion at *every* vertex is supported on sets of
at most three indices. A vertex is encoded by its list of active directions.
This is the hypothesis on the integer inputs in the local section argument. -/
theorem floor_polynomial_vertex_expansion (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (hs : List ℤ) (z : ℤ) {u v : ℝ} (hw : v - u < 1 / 8)
    (loc : cornerAll (fun t => Int.fract (p.eval (t : ℝ)) ∈ Set.Icc u v) hs z)
    (ks : List ℤ) (sub : ks.Sublist hs) :
    ⌊p.eval ((z + ks.sum : ℤ) : ℝ)⌋ =
      (ks.sublists'.map fun ts =>
        if ts.length ≤ 3 then cornerDiff (fun t => ⌊p.eval (t : ℝ)⌋) ts z else 0).sum := by
  refine (cornerDiff_reconstruct (fun t => ⌊p.eval (t : ℝ)⌋) ks z).symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro ts hts
  split
  · rfl
  · exact cornerDiff_floor_polynomial p hp ts (by omega) z hw
      (cornerAll_sublist ((List.mem_sublists'.mp hts).trans sub) loc)

end Niceness.Audit
