import PairedLayoutValid
import PairedLayoutBudget

/-! A common retained set, with the cost of all omitted rows. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid PairedSlope
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
variable {b L u j a t x h v : ℕ}

def Clean (b L u j a t : ℕ) (D : BlockAH (P b L u)) (x : ℕ) :=
  Regular (X b u:ℕ) (P b L u) (Q b L u a t) (U b L u a t) (scaleAH D.band) j
    D.band.degree D.offset x

theorem factor_pos {m : ℕ} (mp : 0 < m) (D : BandAB m) : 0<scaleAH D :=
  Nat.pos_of_mul_pos_left (show 0<D.start*D.width*scaleAH D by rw [scale_eqAH];positivity)

theorem Pick.keep (p : Pick L u j a t) (hb : 1000 ≤ b)
    (l : List (BlockAH (P b L u))) (sz : l.length ≤ count)
    (hr : ∀ D ∈ l, Row b L u j a t D) :
    ∃ A : Finset ℕ, A ⊆ range (P b L u) ∧
      ((range (P b L u) \ A).card:ℝ) ≤ P b L u*loss b u ∧
      ∀ x ∈ A, ∀ D ∈ l, Clean b L u j a t D x := by
  let A := (range (P b L u)).filter fun x => ∀ D ∈ l, Clean b L u j a t D x
  refine ⟨A,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hp := p.target hb
  have e := hp.family_bound l.toFinset
    (fun D => scaleAH D.band) (fun D => D.band.degree) (fun D => D.offset)
    (fun D h => ⟨D.band.power,factor_pos hp.pp _,(hr _ (List.mem_toFinset.mp h)).nested⟩)
  have sc := l.toFinset_card_le.trans sz
  have f := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr sc)
    (by positivity : 0 ≤ 9*P b L u/(X b u:ℝ)^2)
  apply le_trans _ (e.trans (f.trans_eq (by unfold loss;ring)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,ne⟩ := mem_sdiff.mp hx
  simp only [A,mem_filter,hx,true_and] at ne
  push Not at ne
  obtain ⟨D,hd,t⟩ := ne
  exact mem_filter.mpr ⟨hx,D,List.mem_toFinset.mpr hd,t⟩

theorem slope_win {m : ℕ} (mp : 0 < m) (x : ℕ) (D : BlockAH m) :
    (D.win x).slope = (D.win x).width *
      PairedSlope.slope D.band.degree m (scaleAH D.band) D.offset x := by
  have bp := D.band.pos
  have e : (D.band.start:ℝ)*D.band.width*scaleAH D.band = (m:ℝ)^2 := by
    exact_mod_cast scale_eqAH D.band
  simp only [BlockAH.win,PairedSlope.slope,Int.cast_natCast]
  field_simp
  linear_combination -(D.band.degree:ℝ)*(x+(D.offset:ℝ))^(D.band.degree-1)*e

theorem Clean.possible (p : Pick L u j a t) (hb : 1000 ≤ b)
    {D : BlockAH (P b L u)} (h : Clean b L u j a t D x)
    (r : Row b L u j a t D) :
    Progression.Possible (b^t) (b^u) (H b u)
      (numerator j x/(Q b L u a t:ℝ)) (D.win x) := by
  have bp : 0<b := by omega
  have hp := p.target hb
  refine ⟨widthAH hp.pp D.band,r.small,_,slope_win hp.pp x D,?_⟩
  rw [← hp.slope_eq]
  exact Regular.alternatives h hp (factor_pos hp.pp _) r.sep (by positivity)
    (by exact_mod_cast (show (b^u)^2 ≤ X b u by rw [← pow_mul];apply Nat.pow_le_pow_right bp;omega))
    (p.enough hb)

theorem Clean.setup (p : Pick L u j a t) (hb : 1000 ≤ b)
    {D : BlockAH (P b L u)} (h : Clean b L u j a t D x)
    {r G : ℕ} {B C D' τ η E : ℝ} (z : Budget b u t (Q b L u a t) r G B C D' τ η E) :
    Progression.Setup (b^t) (Q b L u a t) (b^u) (H b u) (R b u) ((b^t)^4) G
      (numerator j x) τ E := by
  have bp : 0<b := by omega
  have hp := p.target hb
  have rp : 0<R b u := by unfold R;positivity
  have uq := p.lowerQ
  have ut := p.tu
  refine ⟨le_trans (by omega : 256 ≤ b) (Nat.le_self_pow p.up.ne' _),Nat.pow_le_pow_right bp ut,
    by unfold H;positivity,rp,by positivity,?_,z.gp,z.ep,lt_of_lt_of_le (by positivity) z.lower,
    z.upper.trans (by norm_num),?_,?_⟩
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right bp
    unfold q;omega
  · rw [← hp.slope_eq]
    intro d dp du
    refine (Regular.direct h hp d dp ?_ _).trans z.clean
    exact_mod_cast (show d ≤ X b u^10 from du.le.trans (by
      rw [X,← pow_mul,← pow_mul];apply Nat.pow_le_pow_right bp;omega))
  rw [← hp.slope_eq]
  left
  exact Regular.target h hp (by positivity)
    (by exact_mod_cast (show (b^u)^2 ≤ X b u by rw [← pow_mul];apply Nat.pow_le_pow_right bp;omega))
    (p.enough hb)

end Niceness.Audit.PairedLayout
