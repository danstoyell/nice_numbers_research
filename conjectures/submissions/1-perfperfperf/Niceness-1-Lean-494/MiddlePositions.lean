import MiddleWord

noncomputable section
namespace Niceness.Audit.Core
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {b s : ℕ}

/-- A central quarter of the middle third always supplies enough digits. -/
theorem quarter (h : b ∈ powTwoFamily) (hb : 512 ≤ b)
    (hn : (Circle.band b s).Nonempty) {T : Finset (Fin b)} (ht : (T.card:ℝ) ≤ 1/100*b) :
    ∃ C : Finset ℕ, coreAI (rootLen b) C ∧ rootLen b ≤ 10*C.card ∧
      ∀ i ∈ C, ∃ hi : s+(rootLen b+i) < b, (⟨_,hi⟩ : Fin b) ∉ T := by
  obtain ⟨n,hn⟩ := hn
  obtain ⟨ha,rfl⟩ := mem_filter.mp hn
  have hs := Joint.legal_bands h ha
  dsimp only at hs
  have hu : 100*T.card ≤ b := by
    exact_mod_cast (show 100*(T.card:ℝ) ≤ b by linarith)
  let D := Ico (rootLen b/4) (rootLen b/2)
  let E := D.filter fun i => len b (n^2)+(rootLen b+i) ∈ T.image Fin.val
  have he : E.card ≤ T.card := by
    refine le_trans ?_ (card_image_le (f := Fin.val) (s := T))
    exact card_le_card_of_injOn (fun i => len b (n^2)+(rootLen b+i))
      (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ eq => by simpa using eq)
  refine ⟨D \ E,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
    omega
  · have hD : D.card = rootLen b/2-rootLen b/4 := Nat.card_Ico _ _
    have hde : D.card - E.card ≤ (D \ E).card := le_card_sdiff _ _
    omega
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    obtain ⟨_,hu⟩ := mem_Ico.mp h1
    refine ⟨by omega,fun he => h2 ?_⟩
    exact mem_filter.mpr ⟨h1,mem_image.mpr ⟨_,he,rfl⟩⟩

end Niceness.Audit.Core
