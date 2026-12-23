import UpperLayoutPacket
import UpperLayoutCanonical
import UpperActual

/-!
# The central product of consecutive blocks
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open AuxNiceness.C3.Cost.Carry (wordW)
open scoped Classical ComplexConjugate

variable {b L g t j r a d : ℕ} [NeZero b]

def chunk (f : WeightsAI b) (r a d : ℕ) : Upper.Band where
  a := r
  D := b^a
  width := b^d
  other := false
  shifted := false
  val x := wordW b d (sliceAI f a) x
  bound _x := word_cap f _ _ _

def read (B : Upper.Band) (n : ℕ) := B.val (windowAB B.D B.width (n^B.a:ℕ))

theorem chunk_read (f : WeightsAI b) (r a d n : ℕ) :
    read (chunk f r a d) n = rawAI b a d r n f := evalAI f _ _ _

def pieces (f : WeightsAI b) (r a d t j : ℕ) :=
  chunk f r (a+j*t) (lenAI d t j)

theorem pieces_read (f : WeightsAI b) (ht : 0<t) (r a d n : ℕ) :
    (∏ j ∈ piecesAI d t, read (pieces f r a d t j) n) = rawAI b a d r n f := by
  simp only [pieces,chunk_read,rawAI]
  rw [← splitAI ht (d:=d)]
  simp only [add_assoc]

def list (f h : WeightsAI b) (L g t : ℕ) : ℕ ⊕ ℕ → Upper.Band :=
  Sum.elim (pieces f 2 (bottom L g) (squareDigits g) t)
    (pieces h 3 (cubeStart L g) (cubeDigits L g) t)

theorem central_eq (f h : WeightsAI b) (l : Scale L g t) (n : ℕ) :
    central f h L g n = ∏ u ∈ indices L g t, read (list f h L g t u) n := by
  rw [indices,prod_disjSum]
  simp only [list,Sum.elim_inl,Sum.elim_inr,pieces_read f l.tp,pieces_read h l.tp,central]

def targetDigit {K : ℕ} (Q : ℕ) (f : ZMod K → ℂ) (n : ℕ) :=
  f (Upper.index K (Upper.phase K Q n))

theorem target_read (f h : WeightsAI b) (L g t j n : ℕ) :
    read (list f h L g t (.inr j)) n =
      targetDigit (b^top L g t j) (target h L g t j) n := by
  let a := start L g t j
  let d := digits L g t j
  have bp := NeZero.pos b
  have eq : ((b^d:ℕ):ℝ) * (((n:ℤ):ℝ)^3/((b^top L g t j:ℕ):ℝ)) =
      (((n^3:ℕ):ℤ):ℝ) / ((b^a:ℕ):ℝ) := by
    change _ * (_/((b^(a+d):ℕ):ℝ)) = _
    rw [pow_add]
    push_cast
    field_simp
  change target h L g t j ((windowAB (b^a) (b^d) (n^3:ℕ):ℤ) : ZMod (b^d)) =
    target h L g t j ((⌊((b^d:ℕ):ℝ) * (((n:ℤ):ℝ)^3/((b^top L g t j:ℕ):ℝ))⌋ : ℤ) : ZMod (b^d))
  rw [eq,Int.floor_div_natCast,Int.floor_intCast,windowAB]
  congr 1
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨-(((n^3:ℕ):ℤ) / (b^a:ℕ)/(b^d:ℕ)),by rw [Int.emod_def];ring⟩

end Niceness.Audit.UpperLayout
