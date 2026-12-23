import ManyScaling
import LowSieve

/-! # Exceptions for both powers on the original sieve -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real
open scoped Classical

variable {b m j H N r : ℕ} {κ B η : ℝ}

def nearSet (b m j H n : ℕ) : Finset ℕ :=
  (range m).filter fun i => byEdge H ((n:ℝ)^j/(b:ℝ)^i)

def marginal (N b m j H r : ℕ) : Finset ℕ := (range N).filter fun n =>
  3*r ≤ (nearSet b m j H n).card

theorem marginal_subset (N b m j H r : ℕ) :
    marginal N b m j H r ⊆ rare N b m j r H r := by
  intro n hn
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  let T := (places m r).filter fun i => byEdge H ((n:ℝ)^j/(b:ℝ)^i)
  have hsub : nearSet b m j H n ⊆ T ∪ (range r ∪ Ico (m-r) m) := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have h₁ := mem_range.mp hi
    by_cases h₂ : i < r
    · exact mem_union_right _ (mem_union_left _ (mem_range.mpr h₂))
    by_cases h₃ : i+r ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,le_of_not_gt h₂,h₃⟩,hp⟩)
    exact mem_union_right _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,h₁⟩))
  have h' := (h.trans (card_le_card hsub)).trans (card_union_le _ _)
  have h'' := card_union_le (range r) (Ico (m-r) m)
  rw [card_range,Nat.card_Ico] at h''
  exact mem_filter.mpr ⟨hn,show r ≤ T.card by omega⟩

theorem marginal_rate (hκ : 0 < κ) (hB : 0 < B)
    (hH : 4*exp ((B+4)/κ) ≤ H) (hp : 1 ≤ H)
    (hb : 400000000 ≤ b) (hh : H ≤ b) (hl : exp ((4000*H+8)/κ) ≤ b)
    (hj : j = 2 ∨ j = 3) (hr : κ*b ≤ r) :
    ((marginal (b^rootLen b) b (j*rootLen b) j H r).card:ℝ) ≤
      exp (-B*b) * ((b^rootLen b:ℕ):ℝ) := by
  have hb' : 0 < b := by omega
  have hm : j*rootLen b+1 ≤ 4*b := by unfold rootLen; rcases hj with rfl|rfl <;> omega
  by_cases hmr : r ≤ j*rootLen b
  · apply (Nat.cast_le.mpr (card_le_card (marginal_subset _ _ _ _ _ _))).trans
    exact rare_rate hκ hB hH hp hb hh hl (by positivity) hj
      (by rw [mul_comm j,pow_mul]) hm hmr (by omega) hr hr
  · have he : marginal (b^rootLen b) b (j*rootLen b) j H r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      have h := (mem_filter.mp hn).2.trans (card_le_card (filter_subset _ _))
      rw [card_range] at h
      omega
    rw [he,card_empty,Nat.cast_zero]
    positivity

def crowded (b H : ℕ) (η : ℝ) : Finset ℕ := (range (b^rootLen b)).filter fun n =>
  η*b ≤ ((nearSet b (2*rootLen b) 2 H n).card:ℝ) + (nearSet b (3*rootLen b) 3 H n).card

theorem crowded_subset (h : 6*(r:ℝ) ≤ η*b) :
    crowded b H η ⊆ marginal (b^rootLen b) b (2*rootLen b) 2 H r ∪
      marginal (b^rootLen b) b (3*rootLen b) 3 H r := by
  intro n hn
  obtain ⟨hn,h₀⟩ := mem_filter.mp hn
  have hh : 6*r ≤ (nearSet b (2*rootLen b) 2 H n).card + (nearSet b (3*rootLen b) 3 H n).card :=
    by exact_mod_cast h.trans h₀
  apply mem_union.mpr
  simp only [marginal,mem_filter,hn,true_and]
  omega

theorem tail_cost (hf : b ∈ powTwoFamily) (hb : 512 ≤ b) (B : ℝ) :
    2 * (exp (-(B+3)*b) * ((b^rootLen b:ℕ):ℝ)) ≤ exp (-B*b)*(A b).card := by
  have hN : b^rootLen b ≤ b^2*(A b).card := by
    apply le_trans _ (Nat.mul_le_mul_left _ (Low.full_sieve hf hb))
    rw [←pow_add,Nat.add_sub_of_le (show 2 ≤ rootLen b by unfold rootLen; omega)]
  have hN' : ((b^rootLen b:ℕ):ℝ) ≤ (b:ℝ)^2 * (A b).card := by exact_mod_cast hN
  have hb' : (512:ℝ) ≤ b := by exact_mod_cast hb
  have h₂ : (2:ℝ) ≤ exp b := by linarith [add_one_le_exp (b:ℝ)]
  have h₁ : (b:ℝ) ≤ exp b := by linarith [add_one_le_exp (b:ℝ)]
  have he : 2*(b:ℝ)^2 ≤ exp (3*b) := by
    apply (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₁ 2)
      (by positivity) (by positivity)).trans_eq
    rw [sq,←exp_add,←exp_add]
    congr 1
    ring
  calc
    _ ≤ 2 * (exp (-(B+3)*b) * ((b:ℝ)^2 * (A b).card)) := by gcongr
    _ = (exp (-(B+3)*b) * (2*(b:ℝ)^2)) * (A b).card := by ring
    _ ≤ (exp (-(B+3)*b) * exp (3*b)) * (A b).card := by gcongr
    _ = _ := by rw [←exp_add,show -(B+3)*b+3*b = -B*b by ring]

end Niceness.Audit.Many
