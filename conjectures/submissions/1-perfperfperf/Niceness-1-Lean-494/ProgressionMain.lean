import ProgressionCouple

/-! # Extracting the Gowers averages over the target packet -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid Upper
open scoped Classical

variable {K M D L H : ℕ} [NeZero K] [NeZero M] {τ : ℝ} {X : ℤ}

def main (hd : M=K*D) (A : ZMod M → ℂ) (s : ℕ) :=
  ∑ z : ZMod M, (1/(Fintype.card (ZMod M):ℝ))*
    √(powerAE (s+1) (sliceAE (embedAF hd) A z))

theorem cost (l : List (LinkAE (ZMod K))) {α : ℝ} (h : ∀ q ∈ l, Good L H τ α q) :
    costAE l = (64/τ)^l.length := by
  induction l with
  | nil => simp [costAE]
  | cons p l ih =>
    have he := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons,pow_succ',← he]
    change p.D * costAE l = _
    rw [(h p (by simp)).cost]

theorem main_bound (hd : M=K*D) (tp : 0<τ) (l : List (LinkAE (ZMod K)))
    (h : ∀ q ∈ l, Good L H τ (X/M) q) {A : ZMod M → ℂ} (ha : boundedAE A)
    (hv : varAE 1 A ≤ 4*K) :
    center (slopeAF M X) (l.map LinkAE.p) A ≤
      √((64/τ)^l.length)*main hd A l.length + 2^l.length*((l.length:ℝ)*τ) := by
  have near (q) (hq : q∈l) (i) (hi : i∈q.p.support) :
      nearAE (cyclicAE M).d (slopeAF M X i) (embedAF hd (q.label i)) ⌊τ/(16*K)*M⌋₊ := by
    have r : readyAF (K*L*H) (X/M) 0 (τ/(16*K)) 0 q :=
      fun t ht => ⟨(h q hq).short t ht,(h q hq).aligned t ht,0,by simp⟩
    exact near_linkAF r hd i hi
  have a := alignAE (embedAF hd) (slopeAF M X) (cyclicAE M).d l A near
  have al : alignedAE (embedAF hd) (incAE (slopeAF M X)) l A τ := by
    intro q hq i hi j hj
    apply (a q hq i hi j hj).trans
    apply le_trans _ (align_costAH K M tp)
    change 2*((⌊τ/(16*K)*M⌋₊:ℝ)*varAE (1:ZMod M) A)/Fintype.card (ZMod M) ≤ _
    gcongr
  apply (couple _ _ _ ha ha tp.le al).trans
  simp only [gapAE,sub_self,norm_zero,sum_const_zero,zero_div,zero_add]
  apply add_le_add_left
  rw [main,mul_sum,←cost l h]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (corr_boundAE _ _) (by positivity)

end Niceness.Audit.Progression
