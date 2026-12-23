import CarryContraction

/-!
# A word with many masks far from real characters has small uniformity norm
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

theorem card_le_tally {m : ℕ} {P : ℕ → Prop} {S : Finset ℕ} (hS : S ⊆ range m)
    (hp : ∀ i ∈ S, P i) : S.card ≤ tally m P := by
  have hs : S ⊆ (range m).filter P := fun i hi => mem_filter.mpr ⟨hS hi,hp i hi⟩
  simpa [tally] using card_le_card hs

theorem interior (m : ℕ) (P : ℕ → Prop) :
    tally m P - 2 ≤ tally (m-2) (fun i => P (1+i)) := by
  rcases le_or_gt m 1 with hm|hm
  · have := tally_le m P
    omega
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  have h := tally_shift (n+2) 1 P
  rw [show n+2-1 = n+1 by omega] at h
  simp only [tally, sum_range_succ (n := n)] at h
  simp only [Nat.add_sub_cancel, tally, add_comm 1]
  split at h <;> omega

def FarWord (s : ℕ) (ζ q : ℝ) (b : ℕ) [NeZero b] : Prop :=
  ∀ (m : ℕ) (f : Masks b), (∀ i, Contour.Bounded (f i)) → ∀ S : Finset ℕ,
    S ⊆ range m → (∀ i ∈ S, Circle.Far (f i) ζ) →
      Dual.gowersNorm s (packet m f) ≤ q^(S.card-2)

def UniformWord (s : ℕ) (δ q : ℝ) (b : ℕ) [NeZero b] : Prop :=
  ∀ (m : ℕ) (f : Masks b), (∀ i, Contour.Bounded (f i)) → ∀ S : Finset ℕ,
    S ⊆ range m → (∀ i ∈ S, Dual.gowersNorm s (f i) ≤ δ) →
      Dual.gowersNorm s (packet m f) ≤ q^S.card

theorem word_far (s : ℕ) (hs : 2 ≤ s) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b], FarWord s ζ q b := by
  obtain ⟨ρ,hρ,hρu,B,hB⟩ := gap s hs hζ
  let q := ρ ^ (((2^s*3:ℕ) : ℝ)⁻¹)
  have hq : 0 < q := by unfold q; positivity
  have hqu : q < 1 := Real.rpow_lt_one hρ.le hρu (by positivity)
  have hpow : (q^(2^s))^3 = ρ := by
    rw [← pow_mul]
    exact Real.rpow_inv_natCast_pow hρ.le (by positivity)
  refine ⟨q,hq,hqu,B,?_⟩
  intro b hb inst m f hf S hS hp
  have hc := packet_contract (s := s) (p := 2) (a := 1) (P := fun g => Circle.Far g ζ)
    (by omega) hq hqu.le (fun u hu ha v hv c h => by
      rw [hpow]
      exact hB b hb (u 0) (u 1) (u 2) (hu 0) (hu 1) (hu 2) ha v hv c h)
    m f hf
  refine hc.trans (pow_le_pow_of_le_one hq.le hqu.le ?_)
  have hl := card_le_tally (P := fun i => Circle.Far (f i) ζ) hS hp
  exact (Nat.sub_le_sub_right hl _).trans (interior _ _)

end Niceness.Audit.Carry
