import MiddleBudget

noncomputable section
namespace Niceness.Audit.Core
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost
open Mid PhaseCode InjectiveSample
open scoped Classical

variable {b L e M c g d : ℕ}

/-- A bound uniform over all choices of the actual base above M. -/
theorem absorb (hm : 39002 ≤ M) (hb : M ≤ b) (gL : g ≤ L)
    (hg : g/2+2+d+1 ≤ g) {j : ℕ} (hj : j ≤ b^(L-g+2)) :
    2*((b^(g/2):ℕ):ℝ)*j + ((b^L:ℕ):ℝ)*(39000*(1/(M:ℝ)^(d+1))) ≤
      (b:ℝ)^L/(M:ℝ)^d := by
  have mp : 0 < M := by omega
  have bp : 0 < b := by omega
  have u : b^(g/2)*j*M^(d+1) ≤ b^L := by
    calc
      _ ≤ b^(g/2)*b^(L-g+2)*b^(d+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) (Nat.pow_le_pow_left hb _)
      _ ≤ _ := by rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right bp (by omega)
  have w : (b:ℝ)^(g/2)*j*(M:ℝ)^(d+1) ≤ (b:ℝ)^L := by exact_mod_cast u
  have mr : (39002:ℝ) ≤ M := by exact_mod_cast hm
  push_cast
  rw [show (b:ℝ)^L/(M:ℝ)^d = (b:ℝ)^L*M/(M:ℝ)^(d+1) by rw [pow_succ]; field_simp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left mr (pow_nonneg (Nat.cast_nonneg b) L)]

def divisor (c e : ℕ) := divisorAI order (c*(4*e))

theorem divisor_pos (c e : ℕ) : 0 < divisor c e := (allowanceAI order (c*(4*e))).1

variable [NeZero b] {P : (Fin b → ℂ) → Prop} {q : ℝ}
set_option maxHeartbeats 1600000 in
theorem estimate (hM : Money order M) (hb : M ≤ b)
    (hc : 0 < c) (he : 0 < e) (hl : divisor c e ≤ L)
    (h0 : c*(4*e+4*parts) ≤ L)
    (dy : ∃ u, b=2^u) (hq : 0 < q) (hqu : q ≤ 1)
    (hr : Ready order q P) (hsmall : (q^e)^40*M ≤ 1)
    (f h : WeightsAI b) (C : Finset ℕ) (hC : coreAI L C)
    (hden : L ≤ c*C.card) (hh : ∀ i ∈ C, P (restrict h.f (L+i)))
    (Z U F : ℕ → ℂ) (hZ : ∀ i, ‖Z i‖ ≤ 1) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hF : ∀ i, ‖F i‖ ≤ 1) (ξ : ℝ) :
    let g := L / 10000000
    (jumpsY (b^L) Z).card ≤ b^(L-g+2) →
      ‖rawSumAI L g f h Z U F ξ‖ ≤ (b:ℝ)^L/(M:ℝ)^(L/divisor c e-1) := by
  intro g hj
  obtain ⟨v,hv,hx⟩ := density_loss he hden h0 hc
  obtain ⟨l,ep,eu,y,T,tp,tu,th,cost⟩ := scales hM hb hv hl
  have hm : 39002 ≤ M := hM.1
  have cm : centralAI L g (movedAI g C) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    change L ≤ 100*(40*g+i-40*g) ∧ 100*(40*g+i-40*g) ≤ 99*L
    simpa using hC i hi
  have ok : ∀ i ∈ movedAI g C, P (restrict h.f (loAI L g+i)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change P (restrict h.f (L-40*g+(40*g+j)))
    rw [show L-40*g+(40*g+j)=L+j by unfold g;omega]
    exact hh j hj
  have hv' : parts*(e*(v/parts)+2) ≤ (movedAI g C).card := by
    simpa only [movedAI,card_map] using hx
  have bound := selected l f h (by omega) dy hq hqu hr _ cm hv' ok tp tu th hsmall
    ep eu y cost Z U F hZ hU hF ξ
  obtain ⟨hap,_,hu,_⟩ := (allowanceAI order (c*(4*e))).2 _ _ hl hv
  change 0 < L/divisor c e at hap
  change 4*(L/divisor c e) ≤ g/2 at hu
  have a := absorb (d := L/divisor c e-1) hm hb (Nat.div_le_self _ 10000000)
    (by change g/2+2+(L/divisor c e-1)+1 ≤ g; omega) hj
  rw [Nat.sub_add_cancel hap] at a
  exact bound.trans a

theorem canonical (hM : Money order M) (hb : M ≤ b)
    (hc : 0 < c) (he : 0 < e) (hl : divisor c e ≤ rootLen b)
    (h0 : c*(4*e+4*parts) ≤ rootLen b)
    (dy : ∃ u, b=2^u) (hq : 0 < q) (hqu : q ≤ 1)
    (hr : Ready order q P) (hsmall : (q^e)^40*M ≤ 1)
    (f h : WeightsAI b) (C : Finset ℕ) (hC : coreAI (rootLen b) C)
    (hden : rootLen b ≤ c*C.card) (hh : ∀ i ∈ C, P (restrict h.f (rootLen b+i)))
    (G : ℕ → ℕ → ℂ) (hG : ∀ i j, ‖G i j‖ ≤ 1) (ξ : ℝ) :
    ‖canonicalAI f h G ξ‖ ≤ (b:ℝ)^rootLen b/(M:ℝ)^(rootLen b/divisor c e-1) := by
  let g := rootLen b/10000000
  have big : 18 ≤ b := by have := hM.1; omega
  have gl : 40*g ≤ rootLen b := by unfold g;omega
  rw [canonical_eqAI f h big gl]
  refine estimate hM hb hc he hl h0 dy hq hqu hr hsmall f h C hC hden hh _ _ _
    ?_ ?_ ?_ ξ (top_jumpsAI f h big (Nat.div_le_self (rootLen b) 10000000) G)
  · intro n
    simp only [topAI]
    split
    · exact bounded_mulAI (bounded_mulAI (hG _ _) (part_capAI f _ _ _)) (part_capAI h _ _ _)
    simp
  · intro n
    exact bounded_mulAI (part_capAI f _ _ _) (part_capAI h _ _ _)
  exact fun n => part_capAI h _ _ _

end Niceness.Audit.Core
