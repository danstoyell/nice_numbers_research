import MiddleFar
import CarryUniform
import ManyRegion

/-! Uniform cancellation on the central cube positions. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real Carry AuxNiceness.C3.Cost.Mid
open scoped Classical

theorem common_uniform (t : ℕ) {q : ℝ} (hq : 0 < q) (hqu : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ b ≥ N, ∀ [NeZero b],
      Ready t q (b := b) (Circle.Uniform t δ) := by
  induction t with
  | zero =>
    refine ⟨1,one_pos,1,?_⟩
    intro b hb inst s hs
    simp at hs
  | succ t ih =>
    obtain ⟨d,hd,N,hN⟩ := ih
    by_cases ht : 2 ≤ t+1
    · obtain ⟨a,ha,M,hM⟩ := word_uniform (t+1) ht hq hqu
      refine ⟨min d a,lt_min hd ha,N+M,?_⟩
      intro b hb inst s hs m f hf S hS h
      obtain ⟨h1,h2⟩ := mem_Icc.mp hs
      rcases eq_or_lt_of_le h2 with rfl|h'
      · apply le_trans (hM b (by omega) m f hf S hS (fun i hi =>
          (h i hi _ ht le_rfl).trans (min_le_right _ _)))
        exact pow_le_pow_of_le_one hq.le hqu.le (Nat.sub_le _ _)
      · exact hN b (by omega) _ (mem_Icc.mpr ⟨h1,by omega⟩) m f hf S hS
          (fun i hi j hj hjt => (h i hi j hj (by omega)).trans (min_le_left _ _))
    · refine ⟨d,hd,N,?_⟩
      intro b hb inst s hs
      obtain ⟨h1,h2⟩ := mem_Icc.mp hs
      omega

def middle : Many.Region := fun b s j =>
  ∃ i, rootLen b ≤ 100*i ∧ 100*i ≤ 99*rootLen b ∧ j.val = s+(rootLen b+i)

theorem positions {b s : ℕ} {F : Circle.Masks b} {P : (Fin b → ℂ) → Prop}
    {S : Finset (Fin b)} (h : ∀ j ∈ S, middle b s j ∧ P (F j)) :
    ∃ C : Finset ℕ, coreAI (rootLen b) C ∧ S.card = C.card ∧ selected_positions b s F P C := by
  let offset (j : Fin b) := j.val - (s+rootLen b)
  have eq (j) (hj : j ∈ S) : s+(rootLen b+offset j)=j.val ∧ rootLen b ≤ 100*offset j ∧
      100*offset j ≤ 99*rootLen b := by
    obtain ⟨i,h1,h2,h3⟩ := (h j hj).1
    unfold offset
    omega
  refine ⟨S.image offset,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (eq j hj).2
  · symm
    exact card_image_of_injOn (fun i hi j hj e => Fin.ext
      ((eq i hi).1.symm.trans (by rw [e]; exact (eq j hj).1)))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have e := (eq j hj).1
    refine ⟨e.trans_lt j.isLt,?_⟩
    rw [show (⟨_,e.trans_lt j.isLt⟩ : Fin b) = j by exact Fin.ext e]
    exact (h j hj).2

end Niceness.Audit.Core
