import ManyStripScale

/-! # Rounding a reflected pair of strip scales with a common step length -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many
open scoped Classical

structure Plan (x : ℝ) (L u : ℕ) : Prop where
  xp : 0<x
  xt : x<1
  lp : 0<L
  up : 0<u
  small : (step u:ℝ) ≤ stripRadius x * L

abbrev first (x : ℝ) (L : ℕ) := ⌊stripP x * L⌋₊
abbrev second (x : ℝ) (L : ℕ) := ⌊(1-stripP x) * L⌋₊

variable {x y : ℝ} {L u p j d : ℕ}

theorem Plan.sp (l : Plan x L u) : 0<step u := by have := l.up;unfold step;omega

theorem Plan.round (l : Plan x L u) (hy : 0 ≤ y) :
    y - (step u:ℝ)/L ≤ (⌊y*L⌋₊:ℝ)/L ∧ (⌊y*L⌋₊:ℝ)/L ≤ y + (step u:ℝ)/L := by
  have lp := l.lp
  have pl : 0 < (L:ℝ) := by positivity
  have sp : 1 ≤ (step u:ℝ) := by exact_mod_cast l.sp
  constructor
  · rw [le_div_iff₀ pl,sub_mul,div_mul_cancel₀ _ pl.ne']
    linarith [Nat.sub_one_lt_floor (y*L)]
  rw [div_le_iff₀ pl,add_mul,div_mul_cancel₀ _ pl.ne']
  linarith [Nat.floor_le (show 0 ≤ y*L by positivity)]

theorem Plan.ranges (l : Plan x L u) :
    StripRanges x ((first x L:ℝ)/L) ((second x L:ℝ)/L) ((step u:ℝ)/L) := by
  have xp := l.xp
  have xt := l.xt
  have lp := l.lp
  have sp := l.sp
  have yp : 0 ≤ stripP x := by
    have := lt_min xp (by norm_num : (0:ℝ) < 1/2)
    unfold stripP
    linarith
  have zp : 0 ≤ 1-stripP x := by
    unfold stripP
    linarith [min_le_right x (1/2)]
  exact strip_ranges_of_perturbation xp xt (by positivity) ((div_le_iff₀ (by positivity)).mpr l.small)
    (l.round yp).1 (l.round yp).2 (l.round zp).1 (l.round zp).2

theorem Plan.scale (l : Plan x L u)
    (h : 1000*((step u:ℝ)/L) < (p:ℝ)/L ∧ (p:ℝ)/L + 1004*((step u:ℝ)/L) < 1) :
    Scale L u p := by
  have lp := l.lp
  have pl : 0 < (L:ℝ) := by positivity
  rw [←mul_div_assoc,div_lt_div_iff_of_pos_right pl,←mul_div_assoc,←add_div,
    div_lt_iff₀ pl,one_mul] at h
  exact ⟨l.up,by exact_mod_cast h.1.le,by exact_mod_cast h.2.le⟩

theorem Plan.left (l : Plan x L u) : Scale L u (first x L) := l.scale l.ranges.lowScale
theorem Plan.right (l : Plan x L u) : Scale L u (second x L) := l.scale l.ranges.highScale

theorem Plan.past (l : Plan x L u) (hj : j=2 ∨ j=3)
    (lo : 2*p≤d) (hi : d < low L u p j) :
    2*((p:ℝ)/L) ≤ ((d:ℝ)+1)/L ∧
      ((d:ℝ)+1)/L ≤ j-2+2*((p:ℝ)/L)+4*((step u:ℝ)/L) := by
  have lp := l.lp
  have pl : 0 < (L:ℝ) := by positivity
  constructor
  · rw [←mul_div_assoc,div_le_div_iff_of_pos_right pl]
    exact_mod_cast (show 2*p≤d+1 by omega)
  rw [div_le_iff₀ pl,add_mul,add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ pl.ne',
    div_mul_cancel₀ _ pl.ne']
  unfold low at hi
  have hd : d+1 ≤ (j-2)*L+2*p+4*step u := hi
  have k : 2 ≤ j := by omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr hd
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub k] at h
  push_cast at h ⊢
  exact h

theorem Plan.first_prior (l : Plan x L u) : Prior x L u (first x L) := by
  intro j d hj lo hi
  obtain ⟨dl,du⟩ := l.past hj lo hi
  obtain ⟨a,c⟩ := l.ranges.lowPrior _ _ dl du
  exact ⟨a.le,by linarith [l.xt]⟩

theorem Plan.second_prior (l : Plan x L u) : Prior x L u (second x L) := by
  intro j d hj lo hi
  obtain ⟨dl,du⟩ := l.past hj lo hi
  obtain ⟨a,c⟩ := l.ranges.highPrior _ _ dl du
  exact ⟨by linarith [l.xt],c.le⟩

end Niceness.Audit.StripLayout
