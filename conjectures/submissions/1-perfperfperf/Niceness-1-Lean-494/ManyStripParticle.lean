import ManyStrip
import ManyParticle

/-! # The unchecked digit powers in a strip may mix squares and cubes -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {I : Type} [Fintype I] {K M : ℝ} {n P T N R j b : ℕ} {a : ℤ}
    {h D : I → ℕ} {ps : ℕ → List LawAE} {S : Finset ℕ}

theorem strip_eq {X : ℕ → I → ℤ → ℝ} {x : ℕ}
    (hl : (ps x).length = n) (hh : ∀ i, h i = 2 ∨ h i = 3)
    (hX : ∀ i z, X x i z = ((x:ℝ) + (P:ℝ)*(z:ℝ))^(h i) / D i)
    (b R : ℕ) (α : ℝ) (a : ℤ) (k : Path n × I → ℤ) :
    pathAvg (ps x) (single b R α a (X x) k) =
      integrated R ((a:ℝ)*α) P (fun _ => (x:ℝ))
        (stripCoeff (fun i => h i.2) (fun i => D i.2*b) k 2)
        (stripCoeff (fun i => h i.2) (fun i => D i.2*b) k 3)
        (ps x) (fun i => indexPath n (ps x) i.1) := by
  unfold integrated
  apply congrArg (pathAvg (ps x))
  funext us
  unfold single sparseMean
  apply congrArg (fun t : ℂ => ‖t‖/R)
  apply sum_congr rfl
  intro z _
  apply congrArg Niceness.C3.turnZ
  unfold sparsePhase
  apply congrArg (fun t : ℝ => a*α*z+t)
  unfold Particle.phase
  apply sum_congr rfl
  intro i _
  simp only [hX,index_offset hl,Int.cast_add,Int.cast_natCast,stripCoeff,Nat.cast_mul]
  rcases hh i.2 with hi|hi <;> norm_num [hi,div_eq_mul_inv] <;> ring

theorem strip_particle (hk : 100 ≤ K) (hR : K^(charge n) ≤ R) (hN : K^(charge n) ≤ N)
    (hs : S ⊆ range N) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (ha : a ≠ 0) (hj : j = 2 ∨ j = 3) (hP : 0 < P) (hT : 0 < T)
    (hM : 0 ≤ M) {k : Path n × I → ℤ} (hm : ∀ i, |(k i:ℝ)| ≤ M)
    (hD : ∀ i, h i = j → (P:ℝ)^2 ≤ ((D i*b:ℕ):ℝ))
    (hscale : 2*(K^(charge n)/R)*T < P*(N:ℝ)^(j-1))
    (hsmall : 6*K^(charge n)*P*(|(a:ℝ)|/T+((2^n*Fintype.card I:ℕ):ℝ)*(M/(P:ℝ)^2)) < 1)
    (hgap : ((2^n*Fintype.card I:ℕ):ℝ)*(M/(P:ℝ)^2) ≤ 1/(2*T) ∨ ∃ d U : ℕ,
      a.natAbs < d ∧ 0 < U ∧ T = d*U ∧ ∀ i, h i = j → D i*b ∣ U)
    (hh : ∀ i, h i = 2 ∨ h i = 3) {X : ℕ → I → ℤ → ℝ}
    (hX : ∀ x ∈ S, ∀ i z, X x i z = ((x:ℝ)+(P:ℝ)*(z:ℝ))^(h i) / D i) :
    (∑ x ∈ S, pathAvg (ps x) (single b R (j*P*(x:ℝ)^(j-1)/T) a (X x) k)) ≤ (N:ℝ)/K := by
  have he : Fintype.card (Path n × I) = 2^n*Fintype.card I := by
    simp [Progression.Path,Fintype.card_fun]
  apply le_trans _ (strip_mode (h := fun i => h i.2) (D := fun i => D i.2*b)
    hk hR hN hs hl hp ha hj hP hT hM hm (fun i => hD i.2)
    hscale (by rwa [he]) _ (fun x i => indexPath n (ps x) i.1))
  · apply sum_le_sum
    intro x hx
    exact (strip_eq (hl x hx) hh (hX x hx) _ _ _ _ k).le
  · rw [he]
    rcases hgap with h|⟨d,U,hd,hu,ht,hg⟩
    · exact Or.inl h
    exact Or.inr ⟨d,U,hd,hu,ht,fun i => hg i.2⟩

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.strip_particle
