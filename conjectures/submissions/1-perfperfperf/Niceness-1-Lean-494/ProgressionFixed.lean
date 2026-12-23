import ProgressionPaired
import ProgressionEdges

/-! # Summing retained rows for fixed preliminary displacements -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid Many
open scoped Classical BigOperators

variable {b r s R P K L M D H J G d : ℕ} [NeZero b] [NeZero K] [NeZero M]
  {I T : Finset (Fin b)} {f : Family b} {W Z : ℤ → ℂ}
  {C E τ η ε ζ : ℝ} {v : ZMod K → ℂ}

def allowance (R M K L H J G k d : ℕ) (τ E ε ζ : ℝ) :=
  price M K J G (k+d) τ E (512*ε) ζ +
    fees R (K*L*H) k d ((d:ℝ)*(1024*τ*R))

set_option maxHeartbeats 1500000 in
theorem fixed {X : ℕ → ℤ} {F : ℕ → ℤ → ℂ} {p q φ : ℕ → ℝ}
    {A : Finset ℕ} (hA : A ⊆ range P) (h₁ h₂ : ℕ) (hd : M=K*D)
    (l : List (BlockAH P)) (hl : l ≠ []) (hlen : l.length=d)
    (hplace : ∀ a ∈ l, Place R P a.band.start a.band.degree)
    (rp : 0 < R) (hτ : 1/(R:ℝ) ≤ τ) (tu : τ ≤ 1/128) (ep : 0 ≤ E)
    (a : ∀ x ∈ A, Setup K M L H R J G (X x) τ E)
    (h : ∀ x ∈ A, ∀ w ∈ l, Possible K L H (X x/M) (w.win x))
    (hM : 4*((K*L*H:ℕ):ℝ)/R ≤ 1) (he : endpoint (depth r) * (4*((K*L*H:ℕ):ℝ)/R) ≤ 1)
    (hw : Localized r s T W) (hI : ∀ i ∈ I, i ∉ T)
    (hC : 0 ≤ C) (hf : ∀ i ∈ I, Cost r C (f i))
    (hF : ∀ x ∈ A, unitAE (F x)) (hv : boundedAE v)
    (hφ : Upper.ArcBound P K φ) (hoff : Upper.Offset P K p q φ)
    (hv' : Dual.gowersNorm (depth r+d+2) v ^ (2^(depth r+d+1)) ≤ ε)
    (hZ : ∀ x ∈ A, ∀ z : ℤ, fourAB Z ((x:ℤ)+P*z) h₁ h₂ =
      fourAB (fun n => W n * factors s I f n) ((x:ℤ)+P*z) h₁ h₂ *
      (Upper.nuisance (l.map fun w => w.win x) z *
        orbit (slopeAF M (X x)) (F x) (twinsAG v (p x) (q x)) 0 z))
    (cancel : Cancellation K L H R J (depth r+d) τ A (fun x => X x/M) F (P*ζ))
    (hp : 0 < η) (small : (C ^ (4*I.card))^(2^(depth r+d)) *
      allowance R M K L H J G (depth r) d τ E ε ζ ≤ η^(2^(depth r+d))) :
    ∑ x ∈ A, Paired.line P R h₁ h₂ x Z ≤ P*R*(2*η) := by
  let V := fun x => mainAH hd v (depth r+d) (p x) (q x)
  let U := fun x : ℕ => Upper.cuts R τ (l.map fun w => w.win x)
  have target : ∑ x ∈ A, V x ≤ (P:ℝ)*(512*ε) := by
    apply (sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => main_posAH _ _ _ _ _)).trans
    apply (Upper.pair_sum hφ hoff hd v (depth r+d)).trans
    exact (mul_le_mul_of_nonneg_left hv' (by positivity : (0:ℝ)≤512*P)).trans_eq (by ring)
  have edges : ∑ x ∈ A, U x ≤ (P:ℝ)*(d*(1024*τ*R)) := by
    apply (sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => cuts_nonneg _ _ _)).trans
    rw [←hlen]
    exact all_cuts l hplace hτ tu
  have row (x : ℕ) (hx : x ∈ A) :
      RowBound K L M R H J G (depth r) d τ E (C ^ (4*I.card)) (V x) (U x)
        (Paired.line P R h₁ h₂ x Z / R) (X x/M) (F x) := by
    have ht : ∀ w ∈ (l.map fun a => a.win x), Possible K L H (X x/M) w := by
      intro w hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact h x hx u hu
    have hn : (l.map fun a => a.win x) ≠ [] := by simpa using hl
    have hlen' : (l.map fun a => a.win x).length = d := by rw [List.length_map, hlen]
    have rowx := paired_row (P:=P) (d:=d) (f:=f) (Z:=Z) (W:=W) (X:=X x)
      (I:=I) (F:=F x) (r:=r) (s:=s) (v:=v) (a x hx) hd hM he hw hI hC hf
      (l.map fun w => w.win x) hn hlen' ht (hF x hx) hv x h₁ h₂ (p x) (q x) (by exact hZ x hx)
    exact rowx
  have tp : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have mass : (A.card:ℝ) ≤ P := Nat.cast_le.mpr ((card_le_card hA).trans (card_range _).le)
  have bound := aggregate (r:=fun x => Paired.line P R h₁ h₂ x Z / R) hp tp ep (by positivity : (0:ℝ) ≤ C ^ (4*I.card)) mass
    (fun x _ => by unfold Paired.line; positivity) row target edges cancel small
  rw [←sum_div,div_le_iff₀ (by positivity)] at bound
  exact bound.trans_eq (by ring)

end Niceness.Audit.Progression

#print axioms Niceness.Audit.Progression.fixed
