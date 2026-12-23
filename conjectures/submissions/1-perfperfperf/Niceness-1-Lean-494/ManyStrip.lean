import ManyModes

/-! # Extrapolated strip estimate with the two actual families of digit denominators -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {I : Type} [Fintype I] {K M : ℝ} {n P T N R j : ℕ} {a : ℤ}
    {h D : I → ℕ} {k : I → ℤ} {ps : ℕ → List LawAE} {S : Finset ℕ}

def stripCoeff (h D : I → ℕ) (k : I → ℤ) (j : ℕ) (i : I) :=
  if h i = j then (k i:ℝ)/D i else 0

theorem strip_perturb (hj : j = 2 ∨ j = 3) (h D : I → ℕ) (k : I → ℤ) :
    perturb j 0 (stripCoeff h D k 2) (stripCoeff h D k 3) =
      ∑ i ∈ univ.filter (fun i => h i = j), (k i:ℝ)/D i := by
  rw [sum_filter]
  rcases hj with rfl|rfl <;> simp [perturb,stripCoeff]

theorem strip_mode (hk : 100 ≤ K) (hR : K^(charge n) ≤ R) (hN : K^(charge n) ≤ N)
    (hs : S ⊆ range N) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (ha : a ≠ 0) (hj : j = 2 ∨ j = 3) (hP : 0 < P) (hT : 0 < T)
    (hM : 0 ≤ M) (hm : ∀ i, |(k i:ℝ)| ≤ M) (hD : ∀ i, h i = j → (P:ℝ)^2 ≤ D i)
    (hscale : 2*(K^(charge n)/R)*T < P*(N:ℝ)^(j-1))
    (hsmall : 6*K^(charge n)*P*(|(a:ℝ)|/T+Fintype.card I*(M/(P:ℝ)^2)) < 1)
    (hgap : Fintype.card I * (M/(P:ℝ)^2) ≤ 1/(2*T) ∨ ∃ d U : ℕ,
      a.natAbs < d ∧ 0 < U ∧ T = d*U ∧ ∀ i, h i = j → D i ∣ U)
    (w : ∀ x, I → Path (ps x).length) :
    (∑ x ∈ S, integrated R (angle j P T a x) P (fun _ : I => (x:ℝ))
        (stripCoeff h D k 2) (stripCoeff h D k 3) (ps x) (w x)) ≤ (N:ℝ)/K := by
  let L := univ.filter fun i => h i = j
  let θ := perturb j 0 (stripCoeff h D k 2) (stripCoeff h D k 3)
  have hp' : 0 < K := by linarith
  have hsize : |θ| ≤ Fintype.card I*(M/(P:ℝ)^2) := by
    unfold θ
    rw [strip_perturb hj]
    apply (sparse_sum_size L k D (by positivity : (0:ℝ)<P^2)
      (fun i _ => hm i) (fun i hi => hD i (mem_filter.mp hi).2)).trans
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ L)) (by positivity)
  have hsmall' : 6*K^(charge n)*P*(|(a:ℝ)|/T+|θ|) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hsize _) (by positivity)) hsmall
  have hg : |θ| ≤ 1/(2*T) ∨ ∃ (d : ℕ) (U : ℝ) (z : ℤ),
      a.natAbs < d ∧ 0 < U ∧ (T:ℝ) = d*U ∧ θ = (z:ℝ)/U := by
    rcases hgap with he|⟨d,U,hd,hu,ht,hg⟩
    · exact Or.inl (hsize.trans he)
    obtain ⟨z,hz⟩ := sparse_sum_lattice L k D hu (fun i hi => hg i (mem_filter.mp hi).2)
    right
    refine ⟨d,U,z,hd,by positivity,by exact_mod_cast ht,?_⟩
    rw [show θ = _ from strip_perturb hj h D k]
    exact hz
  have hb := mode_bound (u := (0 : I → ℝ)) hk hN hR hs hl hp ha hj
    (by positivity) (by positivity) hscale hsmall' hg w
  simpa only [Pi.zero_apply,add_zero] using hb

end Niceness.Audit.Many
