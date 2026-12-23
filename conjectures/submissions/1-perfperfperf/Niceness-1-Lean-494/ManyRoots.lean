import ManyTail

/-! # Exponential exceptional set estimate relative to the sieve -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real
open scoped Classical

theorem exceptional_roots {η B : ℝ} (hη : 0 < η) (hB : 0 < B) :
    ∃ H : ℕ, 0 < H ∧ ∃ N₀ : ℕ, ∀ b ∈ powTwoFamily, N₀ ≤ b →
      ((crowded b H η).card:ℝ) ≤ exp (-B*b)*(A b).card := by
  let κ := η / 12
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (4*exp (((B+3)+4)/κ))
  obtain ⟨M,hM⟩ := exists_nat_gt (exp ((4000*H+8)/κ))
  obtain ⟨T,hT⟩ := exists_nat_gt (12/η)
  have hp : 0 < H := Nat.cast_pos.mp (lt_trans (by positivity) hH)
  refine ⟨H,hp,400000000+H+M+T,?_⟩
  intro b hf hb
  have hl : exp ((4000*H+8)/κ) ≤ b := hM.le.trans (Nat.cast_le.mpr (by omega))
  have he : 12/η ≤ b := hT.le.trans (Nat.cast_le.mpr (by omega))
  rw [div_le_iff₀ hη] at he
  let r := ⌈κ*b⌉₊
  have hr : κ*b ≤ r := Nat.le_ceil _
  have hu : (r:ℝ) < κ*b+1 := Nat.ceil_lt_add_one (by positivity)
  have h : 6*(r:ℝ) ≤ η*b := by unfold κ at hu; linarith
  have hm (j : ℕ) (hj : j = 2 ∨ j = 3) := marginal_rate hk (show 0 < B+3 by positivity) hH.le hp
    (by omega : 400000000 ≤ b) (by omega) hl hj hr
  have hc := (card_le_card (crowded_subset (H := H) h)).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add]
  apply (add_le_add (hm 2 (Or.inl rfl)) (hm 3 (Or.inr rfl))).trans
  rw [←two_mul]
  exact tail_cost hf (by omega) B

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.exceptional_roots
