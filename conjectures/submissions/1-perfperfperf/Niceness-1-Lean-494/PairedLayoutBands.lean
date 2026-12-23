import PairedLayoutPacket
import PairedSlopeLaws
import ProgressionPower

/-! All ordinary blocks have admissible scales. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 8000

variable {b L u j a t m d k r : ℕ}

structure Valid (b L u j a t : ℕ) (D : BandAB (P b L u)) : Prop where
  place : Progression.Place (R b u) (P b L u) D.start D.degree
  small : D.width  ≤  b^u
  nested : scaleAH D ∣ P b L u ∨ P b L u ∣ scaleAH D
  sep : j=D.degree → PairedSlope.DisjointBlocks (U b L u a t) (scaleAH D) (b^t) D.width

theorem Scale.wide (l : Scale L u) (bp : 0<b) : R b u^200  ≤  P b L u := by
  have := l.room
  rw [R,← pow_mul];apply Nat.pow_le_pow_right bp;unfold base;omega

theorem Scale.large (l : Scale L u) (hb : 1000 ≤ b) : 1000 ≤ R b u :=
  hb.trans (Nat.le_self_pow (by have := l.up;unfold step;omega) _)

theorem Scale.place (l : Scale L u) (hb : 1000 ≤ b) (hr : r=2 ∨ r=3)
    (lo : low L u  ≤  m) (hi : m ≤ high L u r) :
    Progression.Place (R b u) (P b L u) (b^m) r := by
  have bp : 0<b := by omega
  have := l.room
  refine ⟨le_trans (by decide) (l.large hb),l.wide bp,pow_pos bp _,?_,?_⟩
  · rw [R,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right bp
    unfold base;unfold low at lo;omega
  rcases hr with rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    rw [l.high₂] at hi
    rw [P,R,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right bp;unfold base;omega
  refine Or.inr ⟨rfl,?_⟩
  rw [l.high₃] at hi
  rw [P,← pow_mul,mul_comm (base L u)]
  exact Nat.pow_le_pow_right bp hi

theorem Pick.valid (p : Pick L u j a t) (hb : 1000 ≤ b) (D : BandAB (P b L u))
    (hs : D.start=b^m) (hw : D.width=b^d)
    (lo : low L u  ≤  m) (hi : m+d  ≤  high L u D.degree) (du : d ≤ u)
    (sep : j=D.degree → m+d ≤ a ∨ a+t ≤ m) :
    Valid b L u j a t D := by
  have bp : 0<b := by omega
  have fit := hi.trans (p.levels _)
  have e : scaleAH D = b^(2*base L u-(m+d)) := by
    apply Nat.eq_of_mul_eq_mul_left (by rw [hs,hw];positivity : 0<D.start*D.width)
    rw [scale_eqAH,hs,hw,← pow_add,← pow_add,Nat.add_sub_of_le fit,P,← pow_mul,mul_comm]
  have l := p.lowerQ
  have h := p.upperQ
  refine ⟨by rw [hs];exact p.toScale.place hb D.power lo (by omega),
    by rw [hw];exact Nat.pow_le_pow_right bp du,?_,?_⟩
  · rw [e,P]
    exact (le_total _ _).imp (pow_dvd_pow b) (pow_dvd_pow b)
  intro eq
  rw [e,hw]
  rcases sep eq with z|z
  · left
    refine ⟨b^(a+t-(m+d)),pow_dvd_pow _ (by omega),?_⟩
    rw [U,← pow_add]
    congr 1;unfold q;omega
  right
  refine ⟨b^(m+d-(a+t)),Nat.pow_le_pow_right bp (by omega),?_⟩
  rw [U,← pow_add]
  congr 1;unfold q;omega

end Niceness.Audit.PairedLayout
