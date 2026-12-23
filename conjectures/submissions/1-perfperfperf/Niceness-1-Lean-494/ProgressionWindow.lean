import Progression
import UpperFees

/-! # Linear stages with an additional dilation certificate for each shift law -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid Upper
open scoped Classical

variable {K L H : ℕ} {τ α : ℝ}

def Possible (K L H : ℕ) (α : ℝ) (w : WindowAD) :=
  0 < w.width ∧ w.width ≤ L ∧ ∃ β : ℝ, w.slope=w.width*β ∧
    alternativesAF H (L^2) K w.width α β

variable [NeZero K]

structure Good (L H : ℕ) (τ α : ℝ) (q : LinkAE (ZMod K)) : Prop where
  cost : q.D = 64/τ
  dense : Spread (K*L) τ q.p
  short : ∀ t ∈ q.p.support, t.natAbs ≤ K*L*H
  aligned : ∀ t ∈ q.p.support, alignedAF K (τ/(16*K)) α t (repAF (q.label t))

theorem auxiliary (hp : 0 < H) (large : 256 ≤ L) (kl : K ≤ L)
    (tp : 0 < τ) (tu : τ ≤ 1) (test : alternativesAF H (L^2) K 1 α 0) :
    ∃ q : LinkAE (ZMod K), Good L H τ α q ∧ Seeds K L τ q.p := by
  obtain ⟨q,h,d,a,b⟩ := centered (by decide) hp large kl (by omega) tp tu test
  exact ⟨q,⟨d,a,fun t ht => (h t ht).1,fun t ht => (h t ht).2.1⟩,b⟩

theorem windows (R : ℕ) (hp : 0 < H) (large : 256 ≤ L) (kl : K ≤ L)
    (tp : 0 < τ) (tu : τ ≤ 1) (l : List WindowAD) (h : ∀ b ∈ l, Possible K L H α b) :
    ∃ (st : List (StageAE R)) (q : List (LinkAE (ZMod K))),
      st.length=l.length ∧ st.map StageAE.law=q.map LinkAE.p ∧
      (∀ p ∈ q, Good L H τ α p) ∧
      (∀ f z, fullAE f st z = nuisance l z*f z) ∧
      ∀ n, billAF st n = debit R (K*L*H) τ l n := by
  induction l with
  | nil =>
    refine ⟨[],[],?_⟩
    simp [fullAE,nuisance,billAF,debit]
  | cons b l ih =>
    obtain ⟨st,q,len,law,hq,val,bill⟩ := ih (fun e he => h e (by simp [he]))
    obtain ⟨wp,wu,β,eq,test⟩ := h b (by simp)
    obtain ⟨p,r,d,a,_⟩ := centered wp hp large kl wu tp tu test
    let g := stageAF R r b eq
    refine ⟨g::st,p::q,by simp [len],?_,?_,?_,?_⟩
    · rw [List.map_cons,List.map_cons,law];rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨d,a,fun t ht => (r t ht).1,fun t ht => (r t ht).2.1⟩
      exact hq e he
    · intro f z
      simp only [fullAE,val,show g.val = b.val from stage_valAF _ r _ eq]
      simp [nuisance,mul_assoc]
    · intro n
      rw [billAF,debit,bill,len,show g.H=K*L*H from rfl]
      unfold g
      rw [stage_feeAF,show (b.width:ℝ)*(τ/b.width)=τ by field_simp]

end Niceness.Audit.Progression
