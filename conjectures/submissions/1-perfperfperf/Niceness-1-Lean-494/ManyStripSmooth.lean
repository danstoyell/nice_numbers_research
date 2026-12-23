import ManyStripRoom
import ManyScales
import ParticlePrice

/-! # Nonzero target modes on either interior strip -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {I : Type} [Fintype I] {b t n P T N R j Z : ℕ} {a : ℤ} {τ : ℝ}
    {h D : I → ℕ} {ps : ℕ → List LawAE} {S : Finset ℕ}

theorem strip_smooth (hb : 1000 ≤ b) (ht : 0<t) (ht' : t ≤ b)
    (hu : (b^t)^20 ≤ R) (hr : ((b^t)^32)^charge n ≤ R) (hrn : R ≤ N)
    (hp : R^100 ≤ P) (hT : P*R^100 ≤ T) (hw : T*R^100 ≤ P*N^(j-1))
    (hj : j = 2 ∨ j = 3) (hs : S ⊆ range N) (hl : ∀ x ∈ S, (ps x).length = n)
    (hz : ((b^t)^32)^charge n ≤ Z) (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hps : ∀ x ∈ S, ∀ q ∈ ps x, Spread Z τ q)
    (hc : 2^n*Fintype.card I ≤ t/10) (ha : a ≠ 0) (ha' : a.natAbs ≤ (b^t)^4)
    (hD : ∀ i, h i = j → P^2 ≤ D i*b)
    (hgap : T*R^100 ≤ P^2 ∨ ∃ d U : ℕ, (b^t)^4 < d ∧ 0 < U ∧
      T = d*U ∧ ∀ i, h i = j → D i*b ∣ U)
    (hh : ∀ i, h i = 2 ∨ h i = 3)
    {f : I → ℕ → ℂ} (hf : ∀ i d, ‖f i d‖ ≤ 1)
    {X : ℕ → I → ℤ → ℝ} (hX : ∀ x ∈ S, ∀ i z,
      X x i z = ((x:ℝ) + (P:ℝ)*(z:ℝ))^(h i) / D i) :
    (∑ x ∈ S, sparse R (j*P*(x:ℝ)^(j-1)/T) a (ps x)
      (smoothGroup (((b^t)^20)^4) b f (X x))) ≤
      ((b^t:ℕ):ℝ)*(N/((b^t:ℕ):ℝ)^32) := by
  have bp : 0<b := by omega
  have bl := Nat.le_self_pow ht.ne' b
  have r0 : 1000 ≤ R := hb.trans (bl.trans ((Nat.le_self_pow (by decide) _).trans hu))
  have rp : 0<R := by omega
  have pp := (pow_pos rp 100).trans_le hp
  have tp := (Nat.mul_pos pp (pow_pos rp 100)).trans_le hT
  have hz' : chargeBase b t^charge n ≤ (Z:ℝ) := by unfold chargeBase; exact_mod_cast hz
  have hr' : chargeBase b t^charge n ≤ (R:ℝ) := by unfold chargeBase; exact_mod_cast hr
  have hready (x : ℕ) (hx : x ∈ S) (q : LawAE) (hq : q ∈ ps x) :
      Ready (chargeBase b t) (chargeBase b t^charge n) q :=
    ⟨Z,τ,hz',charge_dense hb ht hτ,hps x hx q hq⟩
  have hm : |(a:ℝ)| ≤ R := by
    have ha1 := ha'.trans ((Nat.pow_le_pow_right (pow_pos bp _) (by decide : 4 ≤ 20)).trans hu)
    have h : |a| ≤ (R:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast ha1
    exact_mod_cast h
  let J := ((b^t)^20)^4
  have hJ : 0 < J := by unfold J; positivity
  have ht10 : 10*(2^n*Fintype.card I) ≤ t := by omega
  have hF : ((2^n*Fintype.card I:ℕ):ℝ)*((J*b:ℕ):ℝ) ≤ (R:ℝ)^5 := by
    unfold J; exact_mod_cast strip_frequency hb ht hu hc
  have hs' := strip_room r0 hp hT (abs_nonneg _) (by positivity) hm hF
    (by unfold chargeBase; positivity) hr'
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mass_cost hb (le_refl (b^3)) ht10) (by positivity))
  apply averaged hJ bp (strip_order hb ht') hf X (fun x => j*P*(x:ℝ)^(j-1)/T)
    a S ps hl (by positivity)
  intro k hM
  refine strip_particle (charge_large hb ht) hr' (hr'.trans (Nat.cast_le.mpr hrn))
    hs hl hready ha hj pp tp (M := ((J*b:ℕ):ℝ)) (by positivity) ?_
    (fun i hi => by exact_mod_cast hD i hi) (strip_width r0 tp hw hr') ?_ ?_ hh hX
  · intro i
    have h : |k i| ≤ ((J*b:ℕ):ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast hM i
    exact_mod_cast h
  · rwa [←mul_div_assoc]
  · rcases hgap with e|⟨d,U,hd,hU,e,hg⟩
    · left
      rw [←mul_div_assoc]
      exact strip_low r0 pp tp e hF
    exact Or.inr ⟨d,U,ha'.trans_lt hd,hU,e,hg⟩

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.strip_smooth
