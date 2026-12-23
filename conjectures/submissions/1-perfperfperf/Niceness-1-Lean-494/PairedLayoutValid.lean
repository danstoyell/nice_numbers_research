import PairedLayoutFull
import PairedLayoutRows

/-! Exact exemptions for the nuisance lists of the paired layout. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid PairedSlope
open scoped Classical
set_option maxRecDepth 8000
variable {b L u j a t x h v : ℕ} [NeZero b]

structure Row (b L u j a t : ℕ) (D : BlockAH (P b L u)) : Prop where
  place : Progression.Place (R b u) (P b L u) D.band.start D.band.degree
  small : D.band.width ≤ b^u
  nested : scaleAH D.band ∣ P b L u ∨ P b L u ∣ scaleAH D.band
  sep : j=D.band.degree → ¬Apart (X b u:ℕ) (Q b L u a t) D.offset →
    (Q b L u a t:ℤ) ∣ D.offset ∧
      DisjointBlocks (U b L u a t) (scaleAH D.band) (b^t) D.band.width

omit [NeZero b] in
theorem apart (bp : 0<b) (hv : v ∈ range (Y b u)) (vl : H b u ≤ v) :
    Apart (X b u:ℕ) (Q b L u a t) v := by
  refine ⟨v,?_,?_,by simp⟩
  · rw [Int.cast_natCast,Nat.abs_cast]
    exact_mod_cast (show (X b u)^610 ≤ v from le_trans
      (by rw [X,← pow_mul];apply Nat.pow_le_pow_right bp;omega : (X b u)^610 ≤ H b u) vl)
  rw [Int.cast_natCast,Nat.abs_cast]
  exact_mod_cast (show v ≤ (X b u)^722 from (mem_range.mp hv).le.trans
    (by rw [X,← pow_mul];apply Nat.pow_le_pow_right bp;omega))

omit [NeZero b] in
theorem apart_add {x q : ℕ} {v h : ℤ} (a : Apart (x:ℝ) q v) (d : (q:ℤ)∣h) :
    Apart (x:ℝ) q (v+h) := by
  obtain ⟨k,l,u,e⟩ := a
  exact ⟨k,l,u,by rw [add_sub_right_comm];exact dvd_add e d⟩

theorem Full.row (p : Pick L u j a t) (hb : 1000 ≤ b)
    (g : ZMod (b^t) → ℂ) (hg : boundedAE g)
    {l : List (BandAB (P b L u))} (hl : Full b L u j a t l)
    (qh : Q b L u a t ∣ h) (hv : v ∈ range (Y b u)) (vl : H b u ≤ v)
    (D : BlockAH (P b L u)) (hd : D ∈ rows p g hg l h v) :
    Row b L u j a t D := by
  have bp : 0<b := by omega
  have dh : (Q b L u a t:ℤ)∣(h:ℤ) := by exact_mod_cast qh
  have av := apart (L:=L) (a:=a) (t:=t) bp hv vl
  have ah := apart_add av dh
  have main (w : ℤ) (hw : Apart (X b u:ℕ) (Q b L u a t) w) (c : Bool) :
      Row b L u j a t ⟨principal p g hg,w,c⟩ := by
    refine ⟨p.toScale.place hb p.kind p.bottom ((Nat.le_add_right _ _).trans p.top),
      Nat.pow_le_pow_right bp p.tu,Or.inl ?_,fun _ n => False.elim (n hw)⟩
    change (P b L u)^2/(b^a*b^t) ∣ P b L u
    rw [p.place]
    have h := p.target hb
    have z : (P b L u)^2=P b L u*Q b L u a t*U b L u a t := by
      rw [pow_two,mul_assoc,← h.product]
    rw [z,Nat.mul_div_cancel_left _ (Nat.mul_pos h.pp h.qp)]
    rw [h.product]
    exact dvd_mul_left _ _
  rw [rows,List.mem_cons,List.mem_cons] at hd
  rcases hd with rfl|rfl|hd
  · exact main _ av _
  · exact main _ ah _
  obtain ⟨C,hc,e⟩ := List.mem_flatMap.mp hd
  have hh := hl.valid C hc
  simp only [copiesAH,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨hh.place,hh.small,hh.nested,fun eq _ => ⟨dvd_zero _,hh.sep eq⟩⟩
  · exact ⟨hh.place,hh.small,hh.nested,fun eq _ => ⟨dh,hh.sep eq⟩⟩
  · exact ⟨hh.place,hh.small,hh.nested,fun _ ne => False.elim (ne av)⟩
  exact ⟨hh.place,hh.small,hh.nested,fun _ ne => False.elim (ne ah)⟩

end Niceness.Audit.PairedLayout
