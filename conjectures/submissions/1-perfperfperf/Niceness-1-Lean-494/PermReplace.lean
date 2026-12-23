import PermInside

/-!
# Replacing the cores by character masks

At fixed lengths the replacement masks and coefficients are independent of the
root. This permits summation over roots before taking absolute values.
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Joint Joint.Perm
open scoped ComplexConjugate

variable {p : Params} {b n m : ℕ}

def replaceMasks (hl : Valid b n) (hr : Room p b n) (f : Masks b) (r : FreqPair) : Masks b :=
  Function.extend (address hl hr) (fun i d => wave (angle p b n r i * d.val)) f

theorem replace_in (hl : Valid b n) (hr : Room p b n) (f : Masks b) (r : FreqPair)
    (i : Positions p b n) : replaceMasks hl hr f r (address hl hr i) =
      fun d => wave (angle p b n r i * d.val) :=
  (address hl hr).injective.extend_apply _ _ i

theorem replace_out (hl : Valid b n) (hr : Room p b n) (f : Masks b) (r : FreqPair)
    {i : Fin b} (hi : i ∉ slots (address hl hr)) : replaceMasks hl hr f r i = f i := by
  apply Function.extend_apply'
  rintro ⟨j,rfl⟩
  exact hi (mem_map.mpr ⟨_,mem_univ _,rfl⟩)

theorem replace_bounded (hl : Valid b n) (hr : Room p b n) {f : Masks b}
    (h : ∀ i, Contour.Bounded (f i)) (r : FreqPair) (i : Fin b) :
    Contour.Bounded (replaceMasks hl hr f r i) := by
  by_cases hi : i ∈ slots (address hl hr)
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [replace_in]
    exact fun d => (wave_norm _).le
  · rw [replace_out hl hr f r hi]; exact h i

theorem replace_value (hb : 2 ≤ b) (hl : Valid b n) (hr : Room p b n)
    (f : Masks b) (r : FreqPair) :
    Contour.wordProduct (replaceMasks hl hr f r) (sample b (word b 2 3 n)) =
      wave (phasePair r (center p b n)) * outerValue hl hr f := by
  rw [Contour.wordProduct, ← prod_mul_prod_compl (slots (address hl hr))]
  congr 1
  · rw [slots, prod_map, ← center_decode hl hr hb, phase_pair_sum, wave_sum]
    exact prod_congr rfl fun i _ => by rw [replace_in]
  · exact prod_congr rfl fun i hi => by rw [replace_out hl hr f r (mem_compl.mp hi)]

def adjointMasks (f : Masks b) : Masks b := fun i d => conj (f i d)

def shiftedProjection (p : Params) (b n : ℕ) (f : Masks b) :=
  ∑ z ∈ strings p b n, complexWeight p b n z *
    Contour.wordProduct f (sample b (rewritten p b n z))

theorem projection_split (p : Params) (b n : ℕ) (f : Masks b) :
    2 * projectedProduct p b n f =
      shiftedProjection p b n f + conj (shiftedProjection p b n (adjointMasks f)) := by
  unfold projectedProduct shiftedProjection
  rw [map_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro z _
  have eq (x : ℂ) : 2 * (x.re:ℂ) = x + conj x := by
    apply Complex.ext <;> simp; ring
  rw [real_weight, ← mul_assoc, eq, map_mul]
  simp only [Contour.wordProduct,adjointMasks,map_prod,starRingEnd_self_apply,add_mul]

theorem shifted_expansion (hb : 2 ≤ b) (hl : Valid b n) (hr : Room p b n) (f : Masks b) :
    shiftedProjection p b n f =
      ∑ r ∈ allFrequencies p b, maskCoeff (innerMasks hl hr f) r *
        Contour.wordProduct (replaceMasks hl hr f r) (sample b (word b 2 3 n)) := by
  have eq : shiftedProjection p b n f = outerValue hl hr f * complexProjection (innerMasks hl hr f) := by
    unfold shiftedProjection complexProjection
    rw [← Equiv.sum_comp (unpack p b n),mul_sum, strings,sum_product,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp only [asPair,Equiv.symm_apply_apply]
    rw [full_split hl hr f (i,j),mul_left_comm]
  rw [eq, complex_expansion, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [replace_value hb]
  ring


theorem same_layout (hl : Valid b n) (hr : Room p b n) (hl' : Valid b m) (hr' : Room p b m)
    (h : len b (n^2) = len b (m^2)) :
    ∃ e : Positions p b n ≃ Positions p b m,
      (∀ i, address hl hr i = address hl' hr' (e i)) ∧
      (∀ r i, angle p b n r i = angle p b m r (e i)) := by
  have ht : len b (n^3) = len b (m^3) := by unfold Valid at *; omega
  have h₂ : width p b n 2 = width p b m 2 := by unfold width; rw [h]
  have h₃ : width p b n 3 = width p b m 3 := by unfold width; rw [ht]
  refine ⟨Equiv.sumCongr (finCongr h₂) (finCongr h₃), ?_, ?_⟩
  · rintro (i|i)
    · exact Fin.ext rfl
    · apply Fin.ext
      change len b (n^2) + (guard p b+i.val) = len b (m^2) + (guard p b+i.val)
      rw [h]
  · rintro r (i|i) <;> rfl

theorem same_coeff (hl : Valid b n) (hr : Room p b n) (hl' : Valid b m) (hr' : Room p b m)
    (h : len b (n^2) = len b (m^2)) (f : Masks b) (r : FreqPair) :
    maskCoeff (innerMasks hl hr f) r = maskCoeff (innerMasks hl' hr' f) r := by
  obtain ⟨e,he,ha⟩ := same_layout hl hr hl' hr' h
  unfold maskCoeff innerMasks
  rw [← e.prod_comp]
  exact prod_congr rfl fun i _ => by rw [he,ha]

theorem same_replace (hl : Valid b n) (hr : Room p b n) (hl' : Valid b m) (hr' : Room p b m)
    (h : len b (n^2) = len b (m^2)) (f : Masks b) (r : FreqPair) :
    replaceMasks hl hr f r = replaceMasks hl' hr' f r := by
  obtain ⟨e,he,ha⟩ := same_layout hl hr hl' hr' h
  funext i
  by_cases hi : i ∈ slots (address hl hr)
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [replace_in, he, replace_in, ha]
  · have h' : i ∉ slots (address hl' hr') := by
      intro hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      obtain ⟨k,rfl⟩ := e.surjective j
      exact hi (mem_map.mpr ⟨k,mem_univ _,he k⟩)
    rw [replace_out hl hr f r hi,replace_out hl' hr' f r h']

theorem same_inner_count (hl : Valid b n) (hr : Room p b n) (hl' : Valid b m) (hr' : Room p b m)
    (h : len b (n^2) = len b (m^2)) (S : Finset (Fin b)) :
    (innerSlots hl hr S).card = (innerSlots hl' hr' S).card := by
  obtain ⟨e,he,_⟩ := same_layout hl hr hl' hr' h
  unfold innerSlots
  rw [card_filter,card_filter,← e.sum_comp]
  exact sum_congr rfl fun i _ => by rw [he]

theorem band_expansion (hb : 2 ≤ b) {s : ℕ} (hl : Valid b m) (hr : Room p b m)
    (hm : len b (m^2) = s) (hroom : ∀ n ∈ A b, Room p b n) (f : Masks b) :
    (∑ n ∈ band b s, shiftedProjection p b n f) =
    ∑ r ∈ allFrequencies p b, maskCoeff (innerMasks hl hr f) r *
       bandSum b s (replaceMasks hl hr f r) := by
  unfold bandSum
  simp only [mul_sum]
  rw [sum_comm (s := allFrequencies p b)]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hA,hs⟩ := mem_filter.mp hn
  have hl' : Valid b n := ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hA).1
  have hr' := hroom n hA
  rw [shifted_expansion hb hl' hr']
  apply sum_congr rfl
  intro r _
  rw [same_coeff hl' hr' hl hr (hs.trans hm.symm), same_replace hl' hr' hl hr (hs.trans hm.symm)]

end Niceness.Audit.Circle
