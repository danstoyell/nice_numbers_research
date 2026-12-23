import ManyStripPlan

/-! # Target blocks containing a designated position in either new strip -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many
open scoped Classical

variable {x : ℝ} {L u p j d a t s b : ℕ}

theorem Plan.down (l : Plan x L u) (hj : j=2 ∨ j=3) (tp : 0<t) (tu : t≤u)
    (lo : stripNext x - (step u:ℝ)/L ≤ ((a+t:ℕ):ℝ)/L)
    (hi : ((a+t:ℕ):ℝ)/L ≤ x + (step u:ℝ)/L) :
    Pick L u (first x L) j a t := by
  have lp := l.lp
  have pl : 0 < (L:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := l.ranges.lowTarget _ lo hi
  rw [←mul_div_assoc,←add_div,div_lt_div_iff_of_pos_right pl] at hl
  rw [←mul_div_assoc,←mul_div_assoc,←sub_div,div_lt_div_iff_of_pos_right pl,lt_sub_iff_add_lt] at hu
  have lo' : first x L+100*step u ≤ a+t := by exact_mod_cast hl.le
  have hi' : a+t+100*step u ≤ 2*first x L := by exact_mod_cast hu.le
  have h := l.left.right
  refine ⟨l.left,hj,tp,tu,Or.inl ⟨?_,hi'⟩,lo',?_⟩
  · unfold step at *
    omega
  rcases hj with rfl|rfl <;> norm_num <;> omega

theorem Plan.upward (l : Plan x L u) (hj : j=2 ∨ j=3) (tp : 0<t) (tu : t≤u)
    (lo : j-x-(step u:ℝ)/L ≤ ((a+t:ℕ):ℝ)/L)
    (hi : ((a+t:ℕ):ℝ)/L ≤ j-stripNext x+(step u:ℝ)/L) :
    Pick L u (second x L) j a t := by
  have lp := l.lp
  have pl : 0 < (L:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := l.ranges.highTarget j _ lo hi
  rw [lt_div_iff₀ pl,add_mul,add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ pl.ne',
    div_mul_cancel₀ _ pl.ne'] at hl
  rw [lt_sub_iff_add_lt,←mul_div_assoc,←add_div,div_lt_iff₀ pl,add_mul,
    div_mul_cancel₀ _ pl.ne'] at hu
  have lo' : (j-2)*L+2*second x L+100*step u ≤ a+t := by
    rcases hj with rfl|rfl <;> norm_num at hl ⊢ <;> exact_mod_cast hl.le
  have hi' : a+t+100*step u ≤ (j-1)*L+second x L := by
    rcases hj with rfl|rfl <;> norm_num at hu ⊢ <;> exact_mod_cast hu.le
  refine ⟨l.right,hj,tp,tu,Or.inr ⟨?_,hi'⟩,?_,hi'⟩
  · unfold low step
    unfold step at lo'
    omega
  omega

theorem middle_iff {i : Fin b} :
    middle x b s i ↔ place s i ∉ stripOutside (rootLen b) (exponent s i) x := by
  unfold middle place exponent
  split_ifs <;> rfl

theorem Plan.pick (l : Plan x (rootLen b) u) (tp : 0<t) (tu : t≤u)
    {i : Fin b} (hi : middle (stripNext x) b s i ∧ ¬middle x b s i)
    (za : a ≤ place s i) (zt : place s i < a+t) :
    ∃ p, Pick (rootLen b) u p (exponent s i) a t ∧ Prior x (rootLen b) u p := by
  rw [middle_iff,middle_iff,not_not] at hi
  obtain ⟨hd,hs⟩ := mem_filter.mp hi.2
  have he := not_or.mp (fun h => hi.1 (mem_filter.mpr ⟨hd,h⟩))
  have lp := l.lp
  have pl : 0 < (rootLen b:ℝ) := by positivity
  have hl : ((place s i:ℝ)+1)/rootLen b ≤ ((a+t:ℕ):ℝ)/rootLen b :=
    div_le_div_of_nonneg_right (by exact_mod_cast zt) pl.le
  have hu : ((a+t:ℕ):ℝ)/rootLen b ≤ ((place s i:ℝ)+1)/rootLen b + (step u:ℝ)/rootLen b := by
    rw [←add_div,div_le_div_iff_of_pos_right pl]
    exact_mod_cast (show a+t ≤ place s i + 1 + step u by unfold step;omega)
  have sp : 0 ≤ (step u:ℝ)/(rootLen b:ℝ) := by positivity
  rcases hs with h|h
  · exact ⟨_,l.down (exponent_cases s i) tp tu
      (by linarith only [sp,he.1,hl]) (by linarith only [h,hu]),l.first_prior⟩
  exact ⟨_,l.upward (exponent_cases s i) tp tu
    (by linarith only [sp,h,hl]) (by linarith only [he.2,hu]),l.second_prior⟩

end Niceness.Audit.StripLayout
