import ManyMoment

/-! # Union bound for arbitrarily positioned exceptions on one power -/
noncomputable section
namespace Niceness.Audit.Many
open Finset
open scoped Classical

variable {b m j H N r K : ℕ} {X : ℝ}

def places (m r : ℕ) := (range m).filter fun i => r ≤ i ∧ i+r ≤ m

def rare (N b m j r H K : ℕ) : Finset ℕ := (range N).filter fun n : ℕ =>
  K ≤ ((places m r).filter (fun i => byEdge H ((n:ℝ)^j/(b:ℝ)^i))).card

def perSet (N b m j H : ℕ) (I : Finset ℕ) :=
  selected N b m j H (fun i : I => m-i.val)

theorem rare_cover (N b m j r H K : ℕ) :
    rare N b m j r H K ⊆
      ((places m r).powersetCard K).biUnion (perSet N b m j H) := by
  intro n hn
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  obtain ⟨I,hi,hk⟩ := exists_subset_card_eq h
  have hsub := hi.trans (filter_subset _ _)
  refine mem_biUnion.mpr ⟨I,mem_powersetCard.mpr ⟨hsub,hk⟩,mem_filter.mpr ⟨hn,?_⟩⟩
  intro i
  have he : i.val < m := mem_range.mp (mem_filter.mp (hsub i.property)).1
  simpa only [Nat.sub_sub_self he.le] using (mem_filter.mp (hi i.property)).2

theorem count_rare (hb : 400000000 ≤ b) (hh : H ≤ b)
    (hN : 0 < N) (hj : j = 2 ∨ j = 3) (hm : b^m = N^j)
    (hX : Real.exp b ≤ X) (hu : X ≤ (N:ℝ)^3)
    (hx : X ≤ ((b^r:ℕ):ℝ)) (hx' : 2*X*(K * (H:ℝ)) ≤ ((b^r:ℕ):ℝ))
    (hA : 2*X ≤ ((b^m:ℕ):ℝ)) :
    ((rare N b m j r H K).card:ℝ) * (((H:ℝ)/2)^K)^2 ≤
      2^m * ((H:ℝ)^K*N + ((H:ℝ)^K)^2*(N/X^(1/1000:ℝ))) := by
  let S := (places m r).powersetCard K
  have hsub : S ⊆ (range m).powerset := fun _ hi =>
    mem_powerset.mpr ((mem_powersetCard.mp hi).1.trans (filter_subset _ _))
  have hsize : (S.card:ℝ) ≤ 2^m := by
    have h := card_le_card hsub
    rw [card_powerset,card_range] at h
    exact_mod_cast h
  have hcount : ((rare N b m j r H K).card:ℝ) ≤
      ∑ I ∈ S, ((perSet N b m j H I).card:ℝ) := by
    exact_mod_cast (card_le_card (rare_cover N b m j r H K)).trans card_biUnion_le
  have hp := (Real.exp_pos _).trans_le hX
  apply (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (((H:ℝ)/2)^K)^2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hsize (by positivity))
  rw [sum_mul,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro I hI
  obtain ⟨hi,hk⟩ := mem_powersetCard.mp hI
  have prop (i : I) : r ≤ i.val ∧ i.val+r ≤ m := (mem_filter.mp (hi i.property)).2
  let a := fun i : I => m-i.val
  have ha : Function.Injective a := by
    intro i k he
    have := prop i
    have := prop k
    unfold a at he
    exact Subtype.ext (by omega)
  have h₀ : ∀ i, r ≤ a i := fun i => by have := prop i; unfold a; omega
  have h₁ : ∀ i, a i + r ≤ m := fun i => by have := prop i; unfold a; omega
  have hkc : Fintype.card I = K := (Fintype.card_coe I).trans hk
  rw [←hkc]
  exact count_fixed ha h₀ h₁ hb hh hN hj hm hX hu hx (by rwa [hkc]) hA

end Niceness.Audit.Many
