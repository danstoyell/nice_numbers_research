import ManyStripValid
import StripEdges
import UpperLayoutPacket

/-! Block validity and disjoint scale ratios on either linear digit range. -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Strip AuxNiceness.C3.Cost.Mid
open AuxNiceness.C3.Cost.Carry (wordW)
open scoped Classical
set_option maxRecDepth 8000

variable {b L u p j a t m d w k r : ℕ}

def Divided (T D K W : ℕ) :=
  (∃ e : ℕ, K∣e ∧ T=D*e) ∨ (∃ e : ℕ, W ≤ e ∧ D=T*e)

structure Band (b L u p j a t : ℕ) (z : Block) : Prop where
  valid : z.Valid (b^L) (b^p) (R b u)
  width : z.width ≤ b^u
  nested : b^p∣z.top
  comparable : T b a t∣z.top ∨ z.top∣T b a t
  sep : j=z.degree → Divided (T b a t) z.top (b^t) z.width

def Linear (L u p j m d : ℕ) :=
  (p ≤ m ∧ m+d ≤ 2*p) ∨ (low L u p j ≤ m ∧ m+d ≤ high L u p j)

theorem Linear.sub (h : Linear L u p j m d) (left : m ≤ k) (right : k+w ≤ m+d) :
    Linear L u p j k w := by unfold Linear at *;omega

theorem Pick.block (z : Pick L u p j a t) (hb : 1000 ≤ b) (B : Block)
    (hz : B.start=b^m) (hw : B.width=b^w) (wu : w≤u)
    (hk : B.degree=2 ∨ B.degree=3) (hr : Linear L u p B.degree m w)
    (sep : j=B.degree → m+w ≤ a ∨ a+t ≤ m) :
    Band b L u p j a t B := by
  have bp : 0<b := by omega
  refine ⟨z.toScale.valid hb hk hr hz hw rfl,by rw [hw];exact Nat.pow_le_pow_right bp wu,?_,?_,?_⟩
  · rw [Block.top,hz,hw,← pow_add]
    unfold Linear low at hr
    exact pow_dvd_pow _ (by omega)
  · rw [Block.top,T,hz,hw,← pow_add,← pow_add]
    exact (le_total _ _).imp (pow_dvd_pow _) (pow_dvd_pow _)
  intro e
  rw [Block.top,T,hz,hw]
  rcases sep e with h|h
  · left
    refine ⟨b^(a+t-(m+w)),pow_dvd_pow _ (by omega),?_⟩
    rw [← pow_add,← pow_add,← pow_add];congr 1;omega
  right
  refine ⟨b^(m+w-(a+t)),Nat.pow_le_pow_right bp (by omega),?_⟩
  rw [← pow_add,← pow_add,← pow_add];congr 1;omega

variable [NeZero b]

def chunk (f : WeightsAI b) (j a t : ℕ) : Block where
  start := b^a
  width := b^t
  degree := j
  weight i := wordW b t (sliceAI f a) i
  cap _ := UpperLayout.word_cap f a t _

theorem read (f : WeightsAI b) (j a t n : ℕ) :
    (chunk f j a t).digit n = rawAI b a t j n f := by
  simp only [Block.digit,chunk,← Nat.cast_pow,evalAI,rawAI]

end Niceness.Audit.StripLayout
