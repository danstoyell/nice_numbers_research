import ManyBudgets
import ManyScales

/-! # The sparse smoothed estimate at the paired integer scales -/
noncomputable section
namespace Niceness.Audit.Many
open Finset PairedLayout Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {I : Type} [Fintype I] {b n L u j a t Z : ℕ} {τ : ℝ} {m : ℤ}
    {v D : I → ℝ} {ps : ℕ → List LawAE} {S : Finset ℕ}

theorem scaled_smoothed (p : Pick L u j a t) (hb : 1000 ≤ b) (hl : L ≤ b)
    (hw : 32*t*charge n ≤ u) (hc : 2^n*Fintype.card I ≤ t/10)
    (hs : S ⊆ range (P b L u)) (hn : ∀ x ∈ S, (ps x).length = n)
    (hz : b^u ≤ Z) (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hp : ∀ x ∈ S, ∀ q ∈ ps x, Spread Z τ q)
    (hm : m ≠ 0) (hm' : m.natAbs ≤ (b^t)^4)
    (hv : ∀ i, |v i| ≤ 2*(P₀ b L u:ℝ)*(R b u:ℝ)^5)
    (hD : ∀ i, (P b L u:ℝ)^2 ≤ D i*b)
    {f : I → ℕ → ℂ} (hf : ∀ i d, ‖f i d‖ ≤ 1)
    {X : ℕ → I → ℤ → ℝ} (hX : ∀ x ∈ S, ∀ i z,
      X x i z = ((x:ℝ)+v i + (P b L u:ℝ)*(z:ℝ))^3 / D i) :
    (∑ x ∈ S, sparse (R b u) (j*(x:ℝ)^(j-1)/PairedLayout.Q b L u a t) m (ps x)
        (smoothGroup ((b^(4500*u))^4) b f (X x))) ≤
      (b*(1280*((((b^3:ℕ):ℝ))+1)))^(2^n*Fintype.card I)*((P b L u:ℝ)/((b^t:ℕ):ℝ)^32) := by
  have bp : 0 < b := by omega
  have hready (x : ℕ) (hx : x ∈ S) (q : LawAE) (hq : q ∈ ps x) :
      Ready (chargeBase b t) (chargeBase b t ^ charge n) q :=
    ⟨Z,τ,(charge_size hb hw).trans (Nat.cast_le.mpr hz),charge_dense hb p.tp hτ,hp x hx q hq⟩
  have hr : chargeBase b t ^ charge n ≤ (R b u:ℝ) := by
    apply (charge_size hb hw).trans
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right bp (by unfold step; omega))
  have hrp : R b u ≤ P b L u := by
    have := p.room
    exact Nat.pow_le_pow_right bp (by unfold base;omega)
  have hm1 : |(m:ℝ)| ≤ ((b^t:ℕ):ℝ)^4 := by
    have h : |m| ≤ (((b^t)^4:ℕ):ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast hm'
    exact_mod_cast h
  have h1 : 1 ≤ ((b^t:ℕ):ℝ)^4 := one_le_pow₀ (by exact_mod_cast (one_le_pow₀ (show 1 ≤ b by omega) : 1 ≤ b^t))
  refine paired_smoothed (J := (b^(4500*u))^4) (s := b^3) (charge_large hb p.tp) hr hrp hs hn hready hm hm1 p.kind h1
    (charge_small p hb hw) (charge_scale p hb hw) (by positivity) hv
    (F := (R b u:ℝ)^4) ?_ ?_ hD ?_ (by positivity) bp (order_size p.toScale hb hl) hf hX
  · exact fun e => by exact_mod_cast budget_square p hb e
  · exact fun _ => by exact_mod_cast budget_cube p hb
  · exact_mod_cast budget_size p hb hc

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.scaled_smoothed
