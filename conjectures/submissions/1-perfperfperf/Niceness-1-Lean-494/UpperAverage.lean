import UpperWindow
import UpperPair

/-!
# The linearized upper-window estimate with both target slopes

This estimate keeps all boundary counts and the failed-test set explicit.
The initial and second lifts may enter every nuisance window. The arc
bound concerns only the displacement of the first two intercepts.
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

structure Family where
  windows : ℕ → List WindowAD
  X : ℕ → ℤ
  Y : ℕ → ℤ
  p : ℕ → ℝ
  q : ℕ → ℝ
  r : ℕ → ℝ
  t : ℕ → ℝ
  bad : Finset ℕ

variable {M D K R S H T s : ℕ} [NeZero K] [NeZero M] {τ E : ℝ}

structure Admissible (M K R S H T s : ℕ) [NeZero M] (τ E : ℝ) (u : Family) : Prop where
  length : ∀ i < T, (u.windows i).length = s
  laws : ∀ i < T, i ∉ u.bad → ∀ w ∈ u.windows i,
    possibleAH K S H τ (u.X i/M) w
  disc : ∀ i < T, i ∉ u.bad →
    discAE R (slopeAF M (u.X i)) (slopeAF M (u.Y i)) (cyclicAE M) (cyclicAE M) E
  relative : ∃ φ, ArcBound T K φ ∧ Offset T K u.p u.q φ

def score (M R s : ℕ) [NeZero M] (f : ZMod K → ℂ) (u : Family) (i : ℕ) :=
  magAE R (row M (u.windows i) (u.X i) (u.Y i) f (u.p i) (u.q i) (u.r i) (u.t i))^(2^s)

def mainCost (s : ℕ) (τ E : ℝ) (f : ZMod K → ℂ) :=
  √((16/τ)^s) * (512 * Dual.gowersNorm (s+2) f ^ (2^(s+1))) + integrationAH s K τ E

def errorCost (R H T : ℕ) (τ : ℝ) (u : Family) :=
  (∑ i ∈ range T, debit R H τ (u.windows i) 0) + (u.bad.card:ℝ)

variable {u : Family} {f : ZMod K → ℂ}

theorem along (rp : 0<R) (hd : M=K*D) (sp : 256≤S) (hp : 0<H)
    (tp : 0<τ) (tu : τ≤1) (ku : (K:ℝ)≤8*S^3*τ) (hs : 0<s) (he : 0≤E)
    (h : Admissible M K R S H T s τ E u) (hf : boundedAE f) :
    ∑ i ∈ range T, score M R s f u i ≤
      T * mainCost s τ E f + errorCost R H T τ u := by
  obtain ⟨φ,hφ,hoff⟩ := h.relative
  let F := score M R s f u
  let G := fun i => mainAH hd f s (u.p i) (u.q i)
  let C := fun i => debit R H τ (u.windows i) 0
  have hc (i : ℕ) : F i ≤ 1 :=
    pow_le_one₀ (by unfold magAE; positivity)
      (mag_capAE rp (row_cap hf (M := M) _ _ _ _ _ _ _))
  have hg (i : ℕ) (hi : i < T) (hn : i ∉ u.bad) :
      F i ≤ √((16/τ)^s)*G i + integrationAH s K τ E + C i := by
    have hl : u.windows i ≠ [] := by
      intro hw
      have := h.length i hi
      simp [hw] at this
      omega
    have hw := point rp hd sp hp tp tu ku _ hl (h.laws i hi hn) he (h.disc i hi hn)
      hf (u.p i) (u.q i) (u.r i) (u.t i)
    rw [h.length i hi] at hw
    exact hw
  have hm := pair_sum hφ hoff hd f s
  have hb := gatherAH (W := T) (fun _ => 1) F G C u.bad (fun _ => by norm_num)
    (Real.sqrt_nonneg _) (show 0 ≤ integrationAH s K τ E by unfold integrationAH lossAE; positivity)
    (fun _ => main_posAH _ _ _ _ _) (fun _ => debit_nonneg _ _ _ _ _) le_rfl
    (show ∑ i ∈ range T, 1*G i ≤ 512*T*Dual.gowersNorm (s+2) f ^ (2^(s+1)) by
      simpa only [G,one_mul] using hm) le_rfl le_rfl hc hg
  simp only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at hb
  refine hb.trans_eq ?_
  unfold mainCost errorCost C
  ring

end Niceness.Audit.Upper
