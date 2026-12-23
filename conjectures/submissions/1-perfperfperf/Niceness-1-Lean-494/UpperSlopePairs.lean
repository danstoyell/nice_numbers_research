import UpperSlopeLinear

/-!
# Many useful differences among a dense set of hits

Use h in [0,2T) to represent the signed difference h−T. This avoids
shortening the interval at either endpoint of a correlation.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open scoped Classical
noncomputable section
variable {T : ℕ} {S : Finset ℕ} {K X : ℝ}

def overlap (T : ℕ) (S : Finset ℕ) (h : ℕ) :=
  S.filter fun i => ∃ j ∈ S, j+T = i+h

theorem pair_count (hs : S ⊆ range T) :
    (S.card:ℝ)^2 ≤ ∑ h ∈ range (2*T), ((overlap T S h).card:ℝ) := by
  have b (i : ℕ) (hi : i ∈ S) : (S.card:ℝ) ≤
      ∑ h ∈ range (2*T), if ∃ j ∈ S, j+T=i+h then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun j => j+T-i)
    · intro j hj
      have hj' := mem_range.mp (hs hj)
      have hi' := mem_range.mp (hs hi)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),j,hj,by dsimp; omega⟩
    intro a _ c _ e
    have hi' := mem_range.mp (hs hi)
    dsimp at e
    omega
  have e := sum_le_sum b
  rw [sum_comm,sum_const,nsmul_eq_mul,← sq] at e
  simpa only [overlap,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using e

theorem many_pairs (hk : 0 < K) (ht : 0 < (T:ℝ))
    (hs : S ⊆ range T) (hcard : (T:ℝ) ≤ K*S.card) :
    ∃ H ⊆ range (2*T), ((2*T:ℕ):ℝ) ≤ 4*K^2*H.card ∧
      ∀ h ∈ H, (T:ℝ) ≤ 4*K^2*(overlap T S h).card := by
  let p := fun h => (T:ℝ) ≤ 4*K^2*(overlap T S h).card
  let H := (range (2*T)).filter p
  refine ⟨H,filter_subset _ _,?_,fun h hh => (mem_filter.mp hh).2⟩
  have u : 4*K^2*(∑ h ∈ range (2*T), ((overlap T S h).card:ℝ)) ≤
      2*T*(T:ℝ)+H.card*(4*K^2*T) := by
    calc
      _ ≤ ∑ h ∈ range (2*T), ((T:ℝ) + if p h then 4*K^2*T else 0) := by
        rw [mul_sum]
        apply sum_le_sum
        intro h _
        split_ifs with e
        · apply le_add_of_nonneg_of_le ht.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Nat.cast_le.mpr ((card_le_card ((filter_subset _ _).trans hs)).trans_eq (card_range T))
        rw [add_zero]
        exact (not_le.mp e).le
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,
        nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  push_cast
  apply le_of_mul_le_mul_left _ ht
  linarith only [u,pow_le_pow_left₀ ht.le hcard 2,
    mul_le_mul_of_nonneg_left (pair_count hs) (show 0 ≤ 4*K^2 by positivity)]

theorem pigeon {H : Finset ℕ} {p : ℕ → ℕ → Prop}
    (hx : 100 ≤ X) (ht : 0 < (T:ℝ)) (hd : (T:ℝ) ≤ X^45*H.card)
    (hh : ∀ h ∈ H, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X^46 ∧ p h q) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X^46 ∧ ∃ G ⊆ H, (T:ℝ) ≤ X^92*G.card ∧
      ∀ h ∈ G, p h q := by
  have xp : 0 < X := by linarith
  let Q := range (⌊X^46⌋₊+1)
  let F := fun q : ℕ => H.filter (fun h : ℕ => 0 < q ∧ (q:ℝ) ≤ X^46 ∧ p h q)
  have hsub : H ⊆ Q.biUnion F := by
    intro h hH
    obtain ⟨q,qp,qu,hq⟩ := hh h hH
    exact mem_biUnion.mpr ⟨q,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor qu)),mem_filter.mpr ⟨hH,qp,qu,hq⟩⟩
  have hq : (Q.card:ℝ) ≤ X^47 := by
    simp only [Q,card_range,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ X^46 by positivity),bigpower hx (by decide : 1≤46),
      absorb hx (by norm_num : (2:ℝ)≤100) (by decide : 46 < 47)]
  obtain ⟨q,_,hmax⟩ := Q.exists_max_image (fun q => (F q).card)
    (nonempty_range_iff.mpr (by omega))
  have b : (T:ℝ) ≤ X^92*(F q).card := by
    have t : H.card ≤ Q.card * (F q).card := by
      apply ((card_le_card hsub).trans card_biUnion_le).trans
      simpa using sum_le_card_nsmul Q (fun p => (F p).card) (F q).card hmax
    have t' : (H.card:ℝ) ≤ Q.card*(F q).card := by exact_mod_cast t
    calc
      _ ≤ X^45 * H.card := hd
      _ ≤ X^45 * (X^47 * (F q).card) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact t'.trans (mul_le_mul_of_nonneg_right hq (by positivity))
      _ = _ := by rw [← mul_assoc,← pow_add]
  obtain ⟨i,hi⟩ : (F q).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,mul_zero] at b
    exact ht.not_ge b
  obtain ⟨_,qp,qu,_⟩ := mem_filter.mp hi
  exact ⟨q,qp,qu,F q,filter_subset _ _,b,fun _ hi => (mem_filter.mp hi).2.2.2⟩

end
end Niceness.Audit.UpperSlope
