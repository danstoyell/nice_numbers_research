import ManyPath
import ManyRoute

/-! # A sequence of paired draws as a box of centered coordinates -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid Many
open scoped BigOperators

variable {K H : ℝ} {ps : List LawAE}

def Ready (K H : ℝ) (p : LawAE) : Prop :=
  ∃ N : ℕ, ∃ τ : ℝ, H ≤ N ∧ 1 ≤ K*(τ/64)^2 ∧ Spread N τ p

theorem path_route {I : Type}
    (hk : 0 < K) (hs : ∀ p ∈ ps, Ready K H p) (w : I → Path ps.length) :
    ∃ l : List (Draw (I → ℤ)), l.length = 2 * ps.length ∧ (∀ a ∈ l, a.ready K H) ∧
      ∀ (f : (I → ℤ) → ℝ) (x : I → ℤ),
        pathAvg ps (fun us => f (x+(fun i => offset (w i) us))) = route f l x := by
  induction ps with
  | nil =>
    refine ⟨[],rfl,by simp,?_⟩
    intro f x
    change f (x+0) = f x
    rw [add_zero]
  | cons p ps ih =>
    obtain ⟨N,τ,hN,ht,step,S,hS,hsize,he⟩ := hs p List.mem_cons_self
    have hc : (N:ℝ) ≤ K*S.card := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hsize hk.le)
      rw [←mul_assoc]
      exact le_mul_of_one_le_left (by positivity) ht
    let a : Draw (I → ℤ) := ⟨N,S,fun i => pick (w i 0) (step,0)⟩
    let b : Draw (I → ℤ) := ⟨N,S,fun i => pick (w i 0) (0,step)⟩
    let w' : I → Path ps.length := fun i j => w i j.succ
    obtain ⟨l,hl,hl',hf⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)) w'
    refine ⟨a::b::l,by simp only [List.length_cons]; omega,?_,?_⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl|rfl|h
      · exact ⟨hN,hS,hc⟩
      · exact ⟨hN,hS,hc⟩
      · exact hl' _ h
    intro f x
    rw [pathAvg,he,route]
    apply expect_congr rfl
    intro m _
    rw [route]
    apply expect_congr rfl
    intro n _
    rw [←hf]
    congr 1
    funext us
    apply congrArg f
    funext i
    simp only [Pi.add_apply,w',a,b,nsmul_eq_mul,offset_cons]
    cases e : w i 0 <;> simp [pick,e,add_assoc]

end Niceness.Audit.Progression
