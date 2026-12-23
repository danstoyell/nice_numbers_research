import ProgressionRow

/-! # The common pointwise estimate for paired and strip rows

Only the sparse exponential sum is averaged over directions on the right.
The final list of laws is independent of every expansion of the structured factors.
-/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid Row FloorRow Many
open scoped Classical BigOperators

variable {K M D L H R J G b r : ℕ} [NeZero K] [NeZero M] [NeZero b]
  {τ E : ℝ} {X : ℤ}

def depth (r : ℕ) := 4 + Depth.totalDirections r

theorem point (s : Setup K M L H R J G X τ E) (hd : M=K*D)
    (hM : 4*((K*L*H:ℕ):ℝ)/R ≤ 1) (he : endpoint (depth r) * (4*((K*L*H:ℕ):ℝ)/R) ≤ 1)
    (l : List WindowAD) (hl : l ≠ []) (h : ∀ w ∈ l, Possible K L H (X/M) w)
    {ι : Type} [Fintype ι] {P : ι → Polynomial ℝ} {S : Set ℤ}
    {F B : ℤ → ℂ} {A : ZMod M → ℂ} {C V : ℝ} {g : ι → Fin b → ℂ}
    (hp : ∀ i, (P i).natDegree ≤ 3) (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hf : unitAE F) (ha : boundedAE A) (hv : varAE 1 A ≤ 4*K)
    (hb : Scalar V B) (hm : Mask (fun _ => B : Unit → ℤ → ℂ) S)
    (hV : 1 ≤ V) (hc : 0 ≤ C) (hg : ∀ i, Cost r C (g i)) :
    let k := depth r
    let n := k+l.length
    ∃ ps : List LawAE, ps.length = n ∧ (∀ p ∈ ps, Spread (K*L) τ p) ∧
    (∀ p ∈ ps, ∀ u ∈ p.support, |u| ≤ ((K*L*H:ℕ):ℤ)) ∧
    ‖𝔼 z : Fin R, (∏ i, g i (readDigit b (P i) z.val)) *
        (B z.val * (Upper.nuisance l z.val * orbit (slopeAF M X) F A 0 z.val))‖ ^ (2^n) ≤
      (C ^ Fintype.card ι * V)^(2^n) *
        (price M K J G n τ E (main hd A n) (total R J (X/M) ps F) +
          bill R (K*L*H) k τ l) := by
  intro k n
  obtain ⟨st,q,p,hs,hq,eq,good,val,bnd,f,hsam,hsize⟩ :=
    stages R k s.hp s.large s.kl s.tp s.tu s.target l h
  refine ⟨q.map LinkAE.p,by rw [List.length_map,hq],?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact (good u hu).dense
  · intro a ha u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    simpa using Int.ofNat_le.mpr ((good v hv).short u hu)
  have ne : st ≠ [] := by
    intro e
    apply hl
    exact List.length_eq_zero_iff.mp (hs.symm.trans (by simp [e]))
  have hu : unitAE (orbit (slopeAF M X) F A 0) := by
    intro z
    rw [orbit,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hf _)
  have inst : Nonempty ↥(grid K L τ) := (nonempty K L τ).to_subtype
  have hrow := mixed_local hsam hp hw s.rp hM hsize hu hb hm hV hc hg st ne he
  dsimp only [k,depth] at eq
  simp only [hs,eq,bnd,val] at hrow
  apply hrow.trans
  have vp := zero_le_one.trans hV
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := s.target_bound hd ha hv hf q good
  rw [hq] at h1
  rw [add_assoc]
  apply add_le_add h1
  unfold bill
  apply add_le_add _ le_rfl
  apply (mul_le_mul_of_nonneg_left (Upper.debit_le R (K*L*H) τ l (k*(K*L*H)))
    (by positivity : (0:ℝ) ≤ 2^k)).trans_eq
  rw [←mul_assoc,←pow_add]

end Niceness.Audit.Progression

#print axioms Niceness.Audit.Progression.point
