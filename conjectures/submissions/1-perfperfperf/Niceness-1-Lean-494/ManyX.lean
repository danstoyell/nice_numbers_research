import ManyPathDetect

/-! # The outer coefficient test over any retained set of root parameters -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl Progression AuxNiceness.C3.Cost.Mid JointHeight
open scoped Classical BigOperators

def charge (n : ℕ) := price (2*pathCost n)

theorem Ready_mono {K H J G : ℝ} {p : LawAE} (h : Ready K H p)
    (hK : K ≤ J) (hH : G ≤ H) : Ready J G p := by
  obtain ⟨N,τ,hN,ht,hp⟩ := h
  exact ⟨N,τ,hH.trans hN,ht.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)),hp⟩

variable {I : Type} [Fintype I] {K P a c d : ℝ} {n N R : ℕ}
    {A : ℕ → I → ℝ} {B C : I → ℝ} {ps : ℕ → List LawAE}
    {β : ℕ → ℝ} {w : ∀ x, I → Path (ps x).length} {S : Finset ℕ}

theorem detect_x (hk : 100 ≤ K) (hN : K^(charge n) ≤ N) (hR : K^(charge n) ≤ R)
    (hs : S ⊆ range N) (hl : ∀ x ∈ S, (ps x).length = n)
    (hp : ∀ x ∈ S, ∀ p ∈ ps x, Ready K (K^(charge n)) p)
    (he : ∀ x ∈ S, sparseLinear (β x) P (A x) B C 0 = quadratic a c d x)
    (h : (N:ℝ) ≤ K*∑ x ∈ S, integrated R (β x) P (A x) B C (ps x) (w x)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^(charge n) ∧
      NearInteger (q*c) (K^(charge n)/R/N) ∧ NearInteger (q*a) (K^(charge n)/R/N^2) := by
  have kp : 0 < K := by linarith
  have np : 0 < (N:ℝ) := (pow_pos kp _).trans_le hN
  have rp : 0 < (R:ℝ) := (pow_pos kp _).trans_le hR
  let f := fun x => if x ∈ S then integrated R (β x) P (A x) B C (ps x) (w x) else 0
  have hf (x : ℕ) (_ : x ∈ range N) : f x ≤ 1 := by
    unfold f
    split
    · rename_i hx
      exact integrated_cap kp (hp x hx) _
    exact zero_le_one
  have high : 1 ≤ K * 𝔼 x ∈ range N, f x := by
    rw [expect_eq_sum_div_card,card_range,←mul_div_assoc,one_le_div np]
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    exact h
  have hd (x : ℕ) (_ : x ∈ range N) (hh : 1 ≤ K^2*f x) :
      Detected (K^(2*pathCost n)) (1/(R:ℝ)) (quadratic a c d x) := by
    by_cases hx : x ∈ S
    · simp only [f,ite_eq_left hx] at hh
      rw [←he x hx,←hl x hx,pow_mul]
      have le : (K^2)^(pathCost (ps x).length) ≤ K^(charge n) := by
        rw [hl x hx,←pow_mul]
        exact grow hk (by unfold charge price; omega)
      exact integrated_detect (bigpower hk (by decide)) (le.trans hR)
        (fun p h => Ready_mono (hp x hx p h) (by simpa using grow hk (by decide : 1≤2)) le) hh
    norm_num [f,hx] at hh
  have err : K^(charge n)*(1/(R:ℝ)) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_one rp]
    exact hR
  have size : (N:ℝ) ≤ K*(range N).card := by
    rw [card_range]
    exact le_mul_of_one_le_left np.le (by linarith)
  obtain ⟨q,hq,hu,_,h1,h2⟩ := extract_fiber hk hN (by positivity) err (Subset.refl _) size hf hd high
  rw [←mul_div_assoc,mul_one] at h1 h2
  exact ⟨q,hq,hu,h1,h2⟩

end Niceness.Audit.Many
