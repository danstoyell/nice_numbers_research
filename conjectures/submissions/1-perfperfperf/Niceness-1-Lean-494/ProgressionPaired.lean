import ProgressionAggregate
import ManyFour

/-! # Application to the four preliminary translates -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid Many
open scoped Classical BigOperators

variable {b r s R P K L M D H J G d : ℕ} [NeZero b] [NeZero K] [NeZero M]
  {I T : Finset (Fin b)} {f : Family b} {W F Z : ℤ → ℂ} {X : ℤ}
  {C E τ : ℝ} {v : ZMod K → ℂ}

theorem paired_row (a : Setup K M L H R J G X τ E) (hd : M=K*D)
    (hM : 4*((K*L*H:ℕ):ℝ)/R ≤ 1) (he : endpoint (depth r) * (4*((K*L*H:ℕ):ℝ)/R) ≤ 1)
    (hw : Localized r s T W) (hI : ∀ i ∈ I, i ∉ T)
    (hC : 0 ≤ C) (hf : ∀ i ∈ I, Cost r C (f i))
    (l : List WindowAD) (hl : l ≠ []) (hlen : l.length=d)
    (h : ∀ w ∈ l, Possible K L H (X/M) w) (hF : unitAE F) (hv : boundedAE v)
    (x h₁ h₂ : ℕ) (p q : ℝ)
    (hZ : ∀ z : ℤ, fourAB Z ((x:ℤ)+P*z) h₁ h₂ =
      fourAB (fun n => W n * factors s I f n) ((x:ℤ)+P*z) h₁ h₂ *
      (Upper.nuisance l z * orbit (slopeAF M X) F (twinsAG v p q) 0 z)) :
    RowBound K L M R H J G (depth r) d τ E (C ^ (4*I.card))
      (mainAH hd v (depth r+d) p q) (Upper.cuts R τ l)
      (Paired.line P R h₁ h₂ x Z / R) (X/M) F := by
  subst d
  let A := fun z : ℤ => fourAB W ((x:ℤ)+P*z) h₁ h₂
  have hmask : Row.Mask (fun _ : Unit => A) (Function.support A) :=
    ⟨fun _ _ => hw.four_bound _ _ _,fun _ z hz => not_not.mp hz⟩
  have hcost (i : Vertex × I) : Cost r C (masks f I i) := signed_cost (hf _ i.2.property) i.1
  obtain ⟨ps,hs,hg,hshort,hb⟩ := point a hd hM he l hl h
    (fun i : Vertex × I => arg_degree s ((x:ℤ)+move h₁ h₂ i.1) P i.2.val)
    (hw.four_window hI x P h₁ h₂) hF (twin_capAH hv p q) (twin_varAH hv p q)
    (hw.four x P h₁ h₂) hmask le_rfl hC hcost
  refine ⟨ps,hs,hg,hshort,?_⟩
  have hcard : Fintype.card (Vertex × I) = 4*I.card := by
    simp [Vertex,Fintype.card_prod]
  simp only [hcard,mul_one,Fintype.expect_eq_sum_div_card,Fintype.card_fin,norm_div,
    Complex.norm_natCast] at hb
  rw [Paired.line,←Fin.sum_univ_eq_sum_range]
  simp only [hZ,four_factors,mul_assoc] at hb ⊢
  exact hb

end Niceness.Audit.Progression
