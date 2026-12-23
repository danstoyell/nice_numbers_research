import CarryFar
import PermActual

/-! # A single small digit threshold for all possible target packets -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real Niceness.Audit.Circle

def PacketSmall {b : ℕ} [NeZero b] (t : ℕ) (κ D : ℝ)
    (S : Finset (Fin b)) (f : Fin b → Fin b → ℂ) :=
  ∀ s, 2 ≤ s → s ≤ t → ∀ (m : ℕ) (g : Carry.Masks b),
    (∀ i, Contour.Bounded (g i)) → ∀ I : Finset ℕ,
    I ⊆ range m → κ*b ≤ I.card → (∀ j ∈ I, ∃ i ∈ S, g j = f i) →
      Dual.gowersNorm s (Carry.packet m g) ≤ exp (-D*b)

def CarryUniform : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ {q : ℝ}, 0 < q → q < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b], Carry.UniformWord s δ q b

theorem carry_all (h : CarryUniform) (t : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b], ∀ s, 2 ≤ s → s ≤ t →
      Carry.UniformWord s δ q b := by
  induction t with
  | zero => exact ⟨1,zero_lt_one,0,fun _ _ _ _ _ _ => by omega⟩
  | succ t ih =>
    obtain ⟨d,hd,N,hN⟩ := ih
    by_cases ht : 2 ≤ t+1
    · obtain ⟨d',hd',N',hN'⟩ := h (t+1) ht hq hq'
      refine ⟨min d d',by positivity,max N N',?_⟩
      intro b hb inst s hs hst m g hg I hI hw
      rcases eq_or_lt_of_le hst with rfl|hlt
      · exact hN' b (max_le_iff.mp hb).2 m g hg I hI fun i hi =>
          (hw i hi).trans (min_le_right _ _)
      · exact hN b (max_le_iff.mp hb).1 s hs (by omega) m g hg I hI fun i hi =>
          (hw i hi).trans (min_le_left _ _)
    · exact ⟨1,zero_lt_one,0,fun _ _ _ _ _ _ => by omega⟩

theorem packet_threshold (h : CarryUniform) (t : ℕ) {κ D : ℝ} (hk : 0 < κ) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b],
      ∀ (S : Finset (Fin b)) (f : Fin b → Fin b → ℂ), (∀ i ∈ S, Uniform t δ (f i)) →
        PacketSmall t κ D S f := by
  have hq : exp (-(D/κ)) < 1 := exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  obtain ⟨δ,hδ,B,hB⟩ := carry_all h t (exp_pos _) hq
  refine ⟨δ,hδ,B,?_⟩
  intro b hb inst S f hs s h₂ ht m g hg I hI hIg hw
  apply (hB b hb s h₂ ht m g hg I hI ?_).trans
  · rw [←exp_nat_mul,exp_le_exp]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hIg hD.le]
  intro j hj
  obtain ⟨i,hi,he⟩ := hw j hj
  rw [he]
  exact hs i hi _ h₂ ht

end Niceness.Audit.Many
