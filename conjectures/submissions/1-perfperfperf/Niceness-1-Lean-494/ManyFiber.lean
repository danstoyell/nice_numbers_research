import ManyExtrapolate
import ManyDensity

/-! # Elimination of one variable from a weighted recurrence -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight
open scoped Classical BigOperators

variable {L m : ℕ} {K a c d ε : ℝ} {S : Finset ℕ} {f : ℕ → ℝ}

def Detected (B ε x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B ∧ NearInteger (q*x) (B*ε)

def price (m : ℕ) := (3+(m+1))*60+m

theorem extract_fiber (hk : 100 ≤ K) (hl : K^(price m) ≤ L)
    (he : 0 ≤ ε) (he' : K^(price m)*ε ≤ 1)
    (hs : S ⊆ range L) (hc : (L:ℝ) ≤ K*S.card)
    (hf : ∀ i ∈ S, f i ≤ 1) (hh : ∀ i ∈ S, 1 ≤ K^2*f i → Detected (K^m) ε (quadratic a c d i))
    (h : 1 ≤ K * 𝔼 i ∈ S, f i) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^(price m) ∧ NearInteger (q*d) (K^(price m)*ε) ∧
      NearInteger (q*c) (K^(price m)*ε/L) ∧ NearInteger (q*a) (K^(price m)*ε/L^2) := by
  have kp : 0 < K := by linarith
  have lp : 0 < (L:ℝ) := (pow_pos kp _).trans_le hl
  obtain ⟨T,hT,ht,hF⟩ := high_points hk hf h
  have ht' : (L:ℝ) ≤ K^3*T.card := by
    apply (hc.trans (mul_le_mul_of_nonneg_left ht kp.le)).trans_eq
    rw [←mul_assoc,←pow_succ']
  obtain ⟨p,hp,hp',U,hU,hu,hg⟩ := common hk lp ht'
    (fun i p => NearInteger (p*quadratic a c d i) (K^m*ε))
    (fun i hi => hh i (hT hi) (hF i hi))
  have hg' (i : ℕ) (hi : i ∈ U) : NearInteger (quadratic (p*a) (p*c) (p*d) i) (K^m*ε) := by
    convert hg i hi using 1
    unfold quadratic
    ring
  have hl' : (K^(3+(m+1)))^60 ≤ L := by
    rw [←pow_mul]
    exact (grow hk (by unfold price; omega)).trans hl
  have hk' := bigpower hk (by omega : 1 ≤ 3+(m+1))
  have err : (K^(3+(m+1)))^60 * (K^m*ε) ≤ 1 := by
    rw [←pow_mul,←mul_assoc,←pow_add]
    exact he'
  obtain ⟨q,hq,hq',h0,h1,h2⟩ := extrapolate hk' hl' (by positivity) err
    (hU.trans (hT.trans hs)) hu hg'
  refine ⟨q*p,by positivity,?_,?_⟩
  · rw [Nat.cast_mul,price,pow_add,pow_mul]
    exact mul_le_mul hq' hp' (by positivity) (by positivity)
  · simp only [Nat.cast_mul,price,pow_add K ((3+(m+1))*60),pow_mul K (3+(m+1)),mul_assoc]
    exact ⟨h0,h1,h2⟩

end Niceness.Audit.Many
