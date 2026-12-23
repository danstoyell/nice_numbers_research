import MiddleSelected

/-! The rate constant uses an auxiliary integer M independent of b. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost
open Mid PhaseCode InjectiveSample
open scoped Classical

variable {b L e M c r H : ℕ}

def Money (r M : ℕ) : Prop := 39002 ≤ M ∧ ∀ a : ℕ, 0 < a → ∀ s ≤ r,
    constantAH s/3 ≤ (1/(M:ℝ)^a)^(4*2^s)*((M^(a*lossAI r):ℕ):ℝ)

theorem arbitrarily_large (r : ℕ) (x : ℝ) : ∃ M : ℕ, x ≤ M ∧ Money r M := by
  obtain ⟨N,hN⟩ := budgetAI r
  obtain ⟨u,hu⟩ := exists_nat_gt x
  exact ⟨u+N+39002,hu.le.trans (by exact_mod_cast (by omega : u ≤ u+N+39002)),
    by omega,hN _ (by omega)⟩

theorem density_loss (he : 0 < e) (h : L ≤ c*H)
    (h0 : c*(4*e+4*parts) ≤ L) (hc : 0 < c) :
    ∃ v : ℕ, L ≤ (c*(4*e))*v ∧ parts*(e*(v/parts)+2) ≤ H := by
  have room := Nat.le_of_mul_le_mul_left (h0.trans h) hc
  let v := H/(2*e)
  have h1 : v*(2*e) ≤ H := Nat.div_mul_le_self _ _
  have h2 : H < (v+1)*(2*e) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by exact Nat.lt_succ_self _)
  have h3 := Nat.div_mul_le_self v parts
  have h4 := Nat.mul_le_mul_right e h3
  refine ⟨v,h.trans ?_,?_⟩
  · rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, one_mul] at h2
    nlinarith
  · nlinarith

theorem scales (hM : Money r M) (hb : M ≤ b) (h : L ≤ c*H)
    (hl : divisorAI r c ≤ L) :
    let g := L/10000000
    let t := g/1000
    let ε := 1/(M:ℝ)^(L/divisorAI r c)
    LayoutAI L g t ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ 1/((b^(g/2):ℕ):ℝ) ≤ ε^4 ∧
    ∃ T : ℕ, 0 < T ∧ T ≤ b^t ∧
    (∀ i ≤ r, T^(40*i) ≤ M^(H/parts)) ∧
    (∀ s ≤ r, constantAH s/3 ≤ ε^(4*2^s)*T) := by
  intro g t ε
  have hm : 0 < M := by have := hM.1;omega
  obtain ⟨ha,hu,hy,hv⟩ := (allowanceAI r c).2 L H hl h
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hr : 0 < lossAI r := by unfold lossAI; omega
  have hε : 0 ≤ ε := by unfold ε; positivity
  refine ⟨⟨rfl,rfl,(Nat.mul_pos ha hr).trans_le hu⟩,hε,one_div_le_one_div_of_le
    (by norm_num : (0:ℝ)<1) (one_le_pow₀ hM1) |>.trans (by norm_num),?_,
    M^(L/divisorAI r c*lossAI r),pow_pos hm _,(Nat.pow_le_pow_right hm hu).trans
      (Nat.pow_le_pow_left hb _),?_,hM.2 _ ha⟩
  · unfold ε
    rw [one_div,one_div,inv_pow,← pow_mul,Nat.cast_pow]
    apply (inv_le_inv₀ (by have : 0 < b := hm.trans_le hb; positivity) (by positivity)).mpr
    exact (pow_le_pow_right₀ hM1 (by rw [mul_comm]; exact hy)).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _)
  intro i hi
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hm (hv _ hi)

end Niceness.Audit.Core
