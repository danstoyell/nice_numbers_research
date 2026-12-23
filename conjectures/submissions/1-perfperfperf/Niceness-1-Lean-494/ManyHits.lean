import WeylQuadratic

/-! # Dense pairs of simultaneous hits and a common small denominator -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl
open scoped Classical

variable {L : ℕ} {K : ℝ} {S : Finset ℕ}

def pairsAt (S : Finset ℕ) (h : ℕ) := S.filter fun i => i+h ∈ S

theorem many_pairs (hs : S ⊆ range L) :
    S.card*S.card ≤ 2 * ∑ h ∈ range L, (pairsAt S h).card := by
  let T := (range L).biUnion fun h => (pairsAt S h).image (fun i => (i,i+h))
  have hT (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (he : i ≤ j) : (i,j) ∈ T := by
    have hu := mem_range.mp (hs hj)
    exact mem_biUnion.mpr ⟨j-i,mem_range.mpr (by omega),mem_image.mpr
      ⟨i,mem_filter.mpr ⟨hi,by rwa [Nat.add_sub_of_le he]⟩,by rw [Nat.add_sub_of_le he]⟩⟩
  have hsub : S ×ˢ S ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    rcases le_total i j with h|h
    · exact mem_union_left _ (hT i j hi hj h)
    exact mem_union_right _ (mem_image.mpr ⟨(j,i),hT j i hj hi h,rfl⟩)
  have ht : T.card ≤ ∑ h ∈ range L, (pairsAt S h).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  rw [←card_product,two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ht (card_image_le.trans ht)))

theorem dense_shifts (hk : 100 ≤ K) (hl : 0 < (L:ℝ)) (hs : S ⊆ range L)
    (hc : (L:ℝ) ≤ K*S.card) :
    ∃ D ⊆ range L, (L:ℝ) ≤ K^3*D.card ∧ ∀ h ∈ D, (L:ℝ) ≤ K^3*(pairsAt S h).card := by
  apply many_in_row (F := fun h => ((pairsAt S h).card:ℝ)) hk hl hl
  · intro h
    exact Nat.cast_le.mpr ((card_le_card ((filter_subset _ _).trans hs)).trans_eq (card_range L))
  have hp : (S.card:ℝ)*S.card ≤ 2 * ∑ h ∈ range L, ((pairsAt S h).card:ℝ) :=
    by exact_mod_cast many_pairs hs
  have h := mul_le_mul hc hc hl.le (hl.le.trans hc)
  linarith only [h,mul_le_mul_of_nonneg_left hp (sq_nonneg K),mul_nonneg (sq_nonneg K)
    (by positivity : (0:ℝ) ≤ ∑ h ∈ range L, ((pairsAt S h).card:ℝ))]

theorem common {X : Type} {S : Finset X} {N : ℝ} {s t : ℕ}
    (hk : 100 ≤ K) (hn : 0 < N) (hc : N ≤ K^s*S.card) (P : X → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^t ∧ P i q) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^t ∧ ∃ T ⊆ S, N ≤ K^(s+(t+1))*T.card ∧ ∀ i ∈ T, P i q := by
  let D := Icc 1 ⌊K^t⌋₊
  let T := fun q => S.filter fun i => P i q
  have kp : 0 < K := by linarith
  have hsub : S ⊆ D.biUnion T := by
    intro i hi
    obtain ⟨q,hq,hu,hp⟩ := h i hi
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hu⟩,mem_filter.mpr ⟨hi,hp⟩⟩
  have hsize : (D.card:ℝ) ≤ K^(t+1) := by
    simp only [D,Nat.card_Icc,Nat.add_sub_cancel]
    exact (Nat.floor_le (by positivity)).trans (grow hk (by omega))
  have hone : 1 ≤ K^t := one_le_pow₀ (by linarith)
  obtain ⟨q,hq,hmax⟩ := D.exists_max_image (fun q => (T q).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hone)⟩⟩
  have hs : S.card ≤ D.card*(T q).card :=
    ((card_le_card hsub).trans card_biUnion_le).trans (by
      simpa using sum_le_card_nsmul D (fun q => (T q).card) (T q).card hmax)
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  refine ⟨q,hq,(Nat.cast_le.mpr hq').trans (Nat.floor_le (by positivity)),T q,
    filter_subset _ _,hc.trans ?_,fun _ hi => (mem_filter.mp hi).2⟩
  rw [pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by exact_mod_cast hs) (mul_le_mul_of_nonneg_right hsize (by positivity))

end Niceness.Audit.Many
