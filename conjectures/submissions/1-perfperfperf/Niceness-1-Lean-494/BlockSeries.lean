import SignedBlocks
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

theorem block_series {p : Params} {b ℓ : ℕ} (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (he : Even b) (hh : b-1 ≤ height p b) (s : ℕ) (hℓ : height p b ^ 2 < b^ℓ)
    {a : ℕ} (ha : a < b-1) {z : ℝ} (hz : 0 ≤ z) :
    (∑ r ∈ offDiagonal p b, z^cost (code b ℓ ((a:ℝ)/(b-1:ℕ)) s r)) ≤
      (1+(2*b+1)*z)^(ℓ+ℓ) - 1 := by
  let q := (a:ℝ)/(b-1:ℕ)
  let d := (rep (b-1) a,rep (b-1) a)
  have hd : d ∈ diagonal b := mem_image.mpr ⟨a,mem_range.mpr ha,rfl⟩
  have hx : d ∉ offDiagonal p b := fun h => (mem_sdiff.mp h).2 hd
  have hsub : insert d (offDiagonal p b) ⊆ allFrequencies p b :=
    insert_subset (diagonal_subset he hh hd) sdiff_subset
  have hin : Set.InjOn (code b ℓ q s) ↑(insert d (offDiagonal p b)) :=
    (decode_inj hf (ref_integer hb a) s hℓ).mono hsub
  have hbox : image (code b ℓ q s) (insert d (offDiagonal p b)) ⊆ box b ℓ := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    cases i <;> exact sym_range hb _ _
  have hsum := (sum_le_sum_of_injOn (f := fun r => z^cost (code b ℓ q s r))
    (g := fun x => z^cost x) _ hin hbox (fun _ _ => le_rfl) (fun _ _ _ => by positivity)).trans
    (generating hz b ℓ)
  rw [sum_insert hx,show cost (code b ℓ q s d) = 0 from code_ref hb ℓ s a,pow_zero,
    add_comm] at hsum
  exact le_sub_iff_add_le.mpr hsum

variable {p : Params} {b n ℓ J : ℕ}

def slot (hs : J*ℓ ≤ width p b n 2) (ht : J*ℓ ≤ width p b n 3)
    (k : Fin J) : Nodes ℓ → Positions p b n :=
  have bound (i : Fin ℓ) : k.val*ℓ+i.val < J*ℓ := by
    have hh := Nat.mul_le_mul_right ℓ (show k.val+1 ≤ J from k.isLt)
    rw [Nat.succ_mul] at hh
    omega
  Sum.elim (fun i => Sum.inl ⟨k.val*ℓ+i.val,lt_of_lt_of_le (bound i) hs⟩)
           (fun i => Sum.inr ⟨k.val*ℓ+i.val,lt_of_lt_of_le (bound i) ht⟩)

theorem slot_inj (hs : J*ℓ ≤ width p b n 2) (ht : J*ℓ ≤ width p b n 3)
    (k : Fin J) : Function.Injective (slot hs ht k) := by
  intro i j h
  cases i <;> cases j <;> simp [slot, Fin.ext_iff] at h ⊢ <;> exact h

theorem slot_bounds (hs : J*ℓ ≤ width p b n 2) (ht : J*ℓ ≤ width p b n 3)
    (k : Fin J) (i : Nodes ℓ) :
    k.val * ℓ ≤ place p b n (slot hs ht k i) ∧
      place p b n (slot hs ht k i) < (k.val+1) * ℓ := by
  cases i <;> simp [slot, place, Nat.succ_mul]

theorem cost_sum (hs : J*ℓ ≤ width p b n 2) (ht : J*ℓ ≤ width p b n 3)
    (q : ℝ) (r : FreqPair) :
    (∑ k : Fin J, cost (code b ℓ q (k.val*ℓ) r)) ≤ count p b n r q := by
  let S := fun k : Fin J => univ.filter fun i => code b ℓ q (k.val*ℓ) r i ≠ 0
  let W := fun k : Fin J => image (slot hs ht k) (S k)
  have hdis : (↑(univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint W := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    obtain ⟨z,_,he⟩ := mem_image.mp hj
    have hx := slot_bounds hs ht i y
    have hy := slot_bounds hs ht j z
    rw [he] at hy
    rcases lt_or_gt_of_ne hij with h|h
    · have := Nat.mul_le_mul_right ℓ (show i.val+1 ≤ j.val from h)
      omega
    · have := Nat.mul_le_mul_right ℓ (show j.val+1 ≤ i.val from h)
      omega
  have hc (k : Fin J) : cost (code b ℓ q (k.val*ℓ) r) = (W k).card :=
    (card_image_of_injective (S k) (slot_inj hs ht k)).symm
  rw [sum_congr rfl (fun k _ => hc k),← card_biUnion hdis]
  apply card_le_card
  intro x hx
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,noise_of_symbol ?_⟩
  cases i <;> exact (mem_filter.mp hi).2

end Niceness.Audit.Joint.Perm
