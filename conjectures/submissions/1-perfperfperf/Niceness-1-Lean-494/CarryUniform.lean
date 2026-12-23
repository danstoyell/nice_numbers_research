import CarryApprox

/-!
# Uniformity gives arbitrarily strong digit contraction with a fixed threshold
-/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

def edgeFactor (s : ℕ) : ℝ := 8*s + (2:ℝ)^s * (4*(1+2*(s:ℝ)))

theorem mesh_ratio {b J : ℕ} [NeZero b] [NeZero J] (hb : J ≤ b) :
    (mesh b J:ℝ) / b ≤ 2/(J:ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos b)) (Nat.cast_pos.mpr (NeZero.pos J))]
  have h : mesh b J * J ≤ 2 * b := by
    rw [mesh,Nat.add_mul,Nat.one_mul,Nat.mul_comm _ J]
    have := Nat.mod_add_div b J
    omega
  exact_mod_cast h

theorem borders_le {s b J : ℕ} [NeZero b] [NeZero J] (hb : J ≤ b) (c : State s) :
    𝔼 w : Draw s b, borders J c w ≤ edgeFactor s * 2 / J := by
  apply (borders_avg J c).trans
  rw [mul_div_assoc (edgeFactor s)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mesh_ratio hb) (by unfold edgeFactor; positivity))
  unfold radius edgeFactor
  push_cast
  exact le_of_eq (by ring)

theorem row_uniform (s : ℕ) (hs : 2 ≤ s) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b], ∀ f : Fin b → ℂ,
      Contour.Bounded f → Dual.gowersNorm s f ≤ δ →
      ∀ v : State s → ℂ, Cap v → ∀ c, legal c → ‖op f v c‖ ≤ r := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (edgeFactor s * 2 / (r/2))
  have hp : 0 < (J:ℝ) := lt_trans (by unfold edgeFactor; positivity) hJ
  let : NeZero J := ⟨(Nat.cast_pos.mp hp).ne'⟩
  have he : edgeFactor s * 2 / J ≤ r / 2 := by
    rw [div_le_iff₀ hp,mul_comm _ (J:ℝ)]
    exact (div_le_iff₀ (by positivity)).mp hJ.le
  refine ⟨(r/2)/(J:ℝ)^(2^s),by positivity,J,?_⟩
  intro b hb inst f hf hsmall v hv c hc
  have ha := (op_model (J := J) hs hf hv hc).trans ((borders_le hb c).trans he)
  have hg : ∀ K, ‖model (b := b) J v c K‖ ≤ 1 := fun K =>
    hv _ (next_legal (NeZero.pos b) _ hc)
  have h' := approx_le hs hf hg c
  rw [le_div_iff₀ (by positivity), mul_comm] at hsmall
  linarith [norm_sub_norm_le (op f v c) (approx J f (model (b := b) J v c) c)]

theorem word_uniform (s : ℕ) (hs : 2 ≤ s) {q : ℝ} (hq : 0 < q) (hqu : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b], UniformWord s δ q b := by
  obtain ⟨δ,hδ,B,hB⟩ := row_uniform s hs (show 0 < q^(2^s) by positivity)
  refine ⟨δ,hδ,B,?_⟩
  intro b hb inst m f hf S hS hp
  have h := packet_contract (s := s) (p := 0) (a := 0)
    (P := fun g : Fin b → ℂ => Dual.gowersNorm s g ≤ δ) (by omega) hq hqu.le
    (fun u hu h v hv c hc => by
      rw [pow_one]
      exact hB b hb (u 0) (hu 0) h v hv c hc) m f hf
  simp only [Nat.sub_zero,Nat.zero_add] at h
  exact h.trans (pow_le_pow_of_le_one hq.le hqu.le
    (card_le_tally hS hp))

end Niceness.Audit.Carry
