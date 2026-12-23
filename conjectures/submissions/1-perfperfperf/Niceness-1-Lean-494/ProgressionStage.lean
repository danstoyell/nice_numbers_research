import ProgressionWindow
import ProgressionLocal

/-! # Structured and linear directions with a common shift bound -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid Upper
open scoped Classical

variable {K L H : ℕ} [NeZero K] {τ α : ℝ}

theorem stages (R k : ℕ) (hp : 0 < H) (large : 256 ≤ L) (kl : K ≤ L)
    (tp : 0 < τ) (tu : τ ≤ 1) (test : alternativesAF H (L^2) K 1 α 0)
    (l : List WindowAD) (h : ∀ b ∈ l, Possible K L H α b) :
    ∃ (st : List (StageAE R)) (q : List (LinkAE (ZMod K))) (p : LawAE),
      st.length=l.length ∧ q.length=k+l.length ∧
      List.replicate k p ++ st.map StageAE.law = q.map LinkAE.p ∧
      (∀ u ∈ q, Good L H τ α u) ∧
      (∀ f z, fullAE f st z = nuisance l z*f z) ∧
      (∀ n, billAF st n = debit R (K*L*H) τ l n) ∧
      ∃ f : (grid K L τ) → ℤ, Many.Samples p f ∧ ∀ u, |f u| ≤ (↑(K*L*H:ℕ):ℤ) := by
  obtain ⟨p,hp',f,hf⟩ := auxiliary hp large kl tp tu test
  obtain ⟨st,q,hs,he,hq,hw,hb⟩ := windows R hp large kl tp tu l h
  have hq' : q.length=l.length := by simpa only [List.length_map,hs] using
    (congrArg List.length he).symm
  refine ⟨st,List.replicate k p ++ q,p.p,hs,?_,?_,?_,hw,hb,fun u => f u,?_,?_⟩
  · simp [hq']
  · simp [he]
  · intro r hr
    rcases List.mem_append.mp hr with a|a
    · rw [(List.mem_replicate.mp a).2]
      exact hp'
    exact hq r a
  · rw [hf]
    exact samples _ _
  · intro u
    have a : f u ∈ p.p.support := by
      rw [hf]
      exact mem_image_of_mem f u.property
    simpa using (Int.ofNat_le.mpr (hp'.short _ a))

end Niceness.Audit.Progression
