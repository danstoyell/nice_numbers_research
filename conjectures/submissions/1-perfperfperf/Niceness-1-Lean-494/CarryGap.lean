import CarryTriple

/-!
# Strict uniform contraction for three successive digits
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

def Contracts (s b : ℕ) [NeZero b] (ζ ρ : ℝ) : Prop :=
  ∀ a f g : Fin b → ℂ, Contour.Bounded a → Contour.Bounded f → Contour.Bounded g →
    Circle.Far f ζ → ∀ v : State s → ℂ, Cap v →
      ∀ c, legal c → ‖op a (op f (op g v)) c‖ ≤ ρ

theorem gap (s : ℕ) (hs : 2 ≤ s) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ B : ℕ, ∀ b ≥ B, ∀ [NeZero b], Contracts s b ζ ρ := by
  obtain ⟨n,rfl⟩ : ∃ n, s = n+2 := ⟨s-2,by omega⟩
  let ε := min (1/4) (ζ^2/16) / 2^n
  let σ := ε / 2^(n+2)
  let τ := min 1 (min (ε/8) (min (ζ^2/8) (σ^2/(1+8*mass (n+2)))))
  let κ := min (1/2) (τ^2/(8*(loss (n+2))^2))
  have he : 0 < ε := by unfold ε; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hm : 0 ≤ mass (n+2) := by unfold mass; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hl : 0 < loss (n+2) := lt_of_lt_of_le zero_lt_one (loss_large _)
  have hk : 0 < κ := by unfold κ; positivity
  have hku : κ ≤ 1/2 := min_le_left _ _
  have hkτ : loss (n+2) * (loss (n+2) * (4*κ)) ≤ τ^2/2 := by
    have h : κ ≤ τ^2/(8*(loss (n+2))^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτ2 : τ ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ ≤ ζ^2/8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ4 : τ ≤ σ^2/(1+8*mass (n+2)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hτ4
  have hi : 2^n * ε = min (1/4) (ζ^2/16) := mul_div_cancel₀ _ (by positivity)
  have he1 := hi.le.trans (min_le_left _ _)
  have he2 := hi.le.trans (min_le_right _ _)
  obtain ⟨B,hB⟩ := exists_nat_gt (2/τ)
  refine ⟨1-κ,by linarith,by linarith,max B (width (n+2)),?_⟩
  intro b hb inst a f g ha hf hg hfar v hv c hc
  obtain ⟨hb1,hb2⟩ := max_le_iff.mp hb
  have hbτ : 2/(b:ℝ) ≤ τ :=
    (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos b))).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hτ).mp (hB.le.trans (Nat.cast_le.mpr hb1)))
  by_contra! h
  obtain ⟨hph,β,hmean,L,hL⟩ := triple hs hb2 ha hf hg hv hc hτ hbτ hk.le hkτ (by linarith)
  have hu : UnitMask (twist β (ph ∘ f)) := twist_unit (fun _ => ph_unit _) _
  have hcost := mean_cost hu (by omega : 0 < n+2) hσ.le
    (hmean.trans (by nlinarith [mul_le_of_le_one_right hτ.le hτ1]))
  have hc' : 2^(n+2) * cost (n+2) (twist β (ph ∘ f)) ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hcost
  obtain ⟨k,hk'⟩ := inverse n hu hc' he1 (hL.trans (by linarith))
  nlinarith [far_max hf hfar hph β k, mul_le_of_le_one_right hτ.le hτ1]

end Niceness.Audit.Carry
