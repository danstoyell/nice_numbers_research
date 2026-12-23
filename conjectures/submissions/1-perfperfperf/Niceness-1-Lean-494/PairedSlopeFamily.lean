import PairedSlopeTests

/-! The exceptional set, uniformly in all vertical and horizontal offsets. -/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

def Fail (X : ℝ) (P Q U V j l : ℕ) (w a r : ℤ) (x : ℕ) :=
  NearInteger (mixed j l P U V w a r x) (2/X^300) ∧
    ¬(j=l ∧ a*U+r*V=0 ∧ ¬ Apart X Q w)

def Regular (X : ℝ) (P Q U V j l : ℕ) (w : ℤ) (x : ℕ) :=
  ∀ a r : ℤ, (a,r) ∈ Box X → ¬ Fail X P Q U V j l w a r x

variable {P Q U V j l x : ℕ} {X : ℝ} {w : ℤ}

theorem Target.bound (h : Target X P Q U j) (alt : l=2 ∨ l=3) (vp : 0<V)
    (pv : V∣P ∨ P∣V) (w : ℤ) :
    (((range P).filter fun x => ¬Regular X P Q U V j l w x).card:ℝ) ≤ 9*P/X^2 := by
  have xp := h.xp
  have pp := h.pp
  have cap : (P:ℝ)^2 ≤ X^2*P^2 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [h.large]))
  have win : Window X 1 (P^2) P :=
    ⟨h.large,h.length,by decide,by positivity,by simpa using cap, by simpa using cap⟩
  apply box_bound win (Fail X P Q U V j l w)
  intro a r hr
  obtain ⟨an,au,ru⟩ := in_box.mp hr
  by_cases ok : j=l ∧ a*U+r*V=0 ∧ ¬ Apart X Q w
  · have e : (range P).filter (Fail X P Q U V j l w a r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => ((mem_filter.mp hi).2).2 ok
    rw [e,card_empty,Nat.cast_zero]
    positivity
  apply le_trans (b:=(↑(Bad X P (mixed j l P U V w a r)).card:ℝ))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hf.1⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_contra! e
  exact ok (h.only ⟨an,au,ru⟩ alt vp pv e.le)

theorem Target.family_bound {ι : Type} (h : Target X P Q U j) (I : Finset ι)
    (V l : ι → ℕ) (w : ι → ℤ)
    (valid : ∀ i ∈ I, (l i=2 ∨ l i=3) ∧ 0<V i ∧ (V i∣P ∨ P∣V i)) :
    (((range P).filter fun x => ∃ i ∈ I,
      ¬Regular X P Q U (V i) j (l i) (w i) x).card:ℝ) ≤ I.card*(9*P/X^2) := by
  let E := fun i => (range P).filter (fun n => ¬Regular X P Q U (V i) j (l i) (w i) n)
  have hs : (range P).filter (fun n => ∃ i ∈ I,
      ¬Regular X P Q U (V i) j (l i) (w i) n) ⊆ I.biUnion E := by
    intro n hn
    obtain ⟨ha,i,hi,hp⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hp⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨kind,vp,pv⟩ := valid i hi
  exact h.bound kind vp pv _

end Niceness.Audit.PairedSlope
