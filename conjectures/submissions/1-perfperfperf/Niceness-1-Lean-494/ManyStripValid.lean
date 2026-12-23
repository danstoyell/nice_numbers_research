import ManyStripScale
import StripBlock

/-! # Validity of linear windows and edge bounds in the nonlinear interval -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many
open scoped Classical

variable {L u p j a t s b d w : ℕ} {i : Fin b}

theorem Scale.place (l : Scale L u p) (hb : 1000 ≤ b) (hj : j=2 ∨ j=3)
    (hd : p≤d) (hd' : d≤high L u p j) :
    Strip.Place (R b u) (b^L) (b^d) j := by
  have bp : 0 < b := by omega
  have ha := l.left
  have hc := l.right
  refine ⟨le_trans (by decide : 100 ≤ 1000) (l.large hb),?_,?_,?_,hj⟩
  · rw [R,←pow_mul];exact Nat.pow_le_pow_right bp (by omega)
  · rw [R,←pow_mul];exact Nat.pow_le_pow_right bp (by omega)
  rw [R,←pow_mul,←pow_add,←pow_mul]
  apply Nat.pow_le_pow_right bp
  rcases hj with rfl|rfl <;> norm_num [high] at hd' <;> omega

theorem Scale.place_prior (l : Scale L u p) (hb : 1000 ≤ b)
    (hi : i ∈ region b s L u p) :
    Strip.Place (R b u) (b^L) (b^(Many.place s i)) (exponent s i) := by
  have hj := exponent_cases s i
  have := l.cut hj
  obtain ⟨lo,hi⟩ := region_mem hi
  exact l.place hb hj (by omega) (by omega)

theorem Scale.valid (l : Scale L u p) (hb : 1000 ≤ b) (hj : j=2 ∨ j=3)
    (loc : (p ≤ d ∧ d+w ≤ 2*p) ∨ (low L u p j ≤ d ∧ d+w ≤ high L u p j))
    {z : Strip.Block} (hd : z.start = b^d) (hw : z.width = b^w) (hk : z.degree = j) :
    z.Valid (b^L) (b^p) (R b u) := by
  have bp : 0 < b := by omega
  have hr := l.cut hj
  have lo : p ≤ d := by unfold low at loc;omega
  have hi : d ≤ high L u p j := by unfold low at hr loc;omega
  refine ⟨by rw [hd,hk];exact l.place hb hj lo hi, by rw [hw];positivity,?_⟩
  rw [Strip.Block.top,hw,hd,hk,R,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
  rcases loc with ⟨_,e⟩|⟨e,_⟩
  · exact Or.inl (pow_dvd_pow b (by omega))
  right
  apply Nat.pow_le_pow_right bp
  unfold low at e
  rw [mul_comm L]
  omega

theorem Pick.valid (l : Pick L u p j a t) (hb : 1000 ≤ b)
    {z : Strip.Block} (hd : z.start = b^a) (hw : z.width = b^t) (hk : z.degree = j) :
    z.Valid (b^L) (b^p) (R b u) :=
  l.toScale.valid hb l.kind l.band hd hw hk

end Niceness.Audit.StripLayout
