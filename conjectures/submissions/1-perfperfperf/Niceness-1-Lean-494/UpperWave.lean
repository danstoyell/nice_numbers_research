import UpperScale

/-! # A uniform bound for short quadratic and cubic waves in each cell -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 4000

def charge (R W : ℕ) := 11 * nominal R W / (accuracy R:ℝ)

variable {R P W c : ℕ} {a : ℝ}

theorem charge_pos (R W : ℕ) : 0 ≤ charge R W := by unfold charge; positivity

namespace Cell

theorem quad (h : Cell R P W c) (lo : 1 ≤ |a| * nominal R W) (hi : |a| ≤ cap R P)
    (u v : ℝ) :
    ‖∑ i ∈ range W, turnZ (a*i^2+u*i+v)‖ ≤ charge R W := by
  have h1 : 1 ≤ 2*|a| *nominal R W := by linarith
  have h2 : 12*|a| *(accuracy R:ℝ)^10 ≤ 1 :=
    le_trans (by gcongr) h.cap_square
  have hh (x y : ℝ) := low_quadratic h.accuracy_ok h.length_ok h.width_ok h1 h2 x y
  have hc : 8 * nominal R W / (accuracy R:ℝ) ≤ charge R W := by unfold charge; gcongr; norm_num
  rcases le_or_gt 0 a with ha|ha
  · rw [abs_of_nonneg ha] at hh
    exact (hh u v).trans hc
  · rw [abs_of_neg ha] at hh
    rw [← RCLike.norm_conj (∑ i ∈ range W, turnZ (a*i^2+u*i+v)),map_sum]
    have he (i : ℕ) : conj (turnZ (a*i^2+u*i+v)) = turnZ (-a*i^2 + -u*i + -v) := by
      rw [← turn_neg]
      congr 1
      ring
    simp_rw [he]
    exact (hh (-u) (-v)).trans hc

theorem cube (h : Cell R P W c) (lo : 1 ≤ a * (nominal R W:ℝ)^2)
    (hi : a ≤ cap R P) (u v w : ℝ) :
    ‖∑ i ∈ range W, turnZ (a*i^3+u*i^2+v*i+w)‖ ≤ charge R W :=
  cubicAC h.accuracy_ok h.length_ok h.width_ok lo
    (le_trans (by gcongr) h.cap_high) u v w

end Cell

def phaseBase (R P n : ℕ) : ℝ := (n:ℝ)^3/((P:ℝ)*R^23)

def phaseDiff (R P c p i : ℕ) := phaseBase R P (p+i) - phaseBase R P (p+i+R^23*c)

def weight (R P c p i : ℕ) := fejAB (modes R) (phaseDiff R P c p i)

def freq (P c : ℕ) (j : ℤ) : ℝ := -(3*(c:ℝ)*j/P)

theorem weight_pos (R P c p i : ℕ) : 0 ≤ weight R P c p i := fej_posAB _ _

theorem Cell.phase_id (h : Cell R P W c) (p : ℕ) (j : ℤ) :
    ∃ u v : ℝ, ∀ i : ℕ, j * phaseDiff R P c p i = freq P c j * i^2 + u*i + v := by
  have pp := h.pp
  have rp := h.rp
  let v := (R:ℝ)^23*c
  refine ⟨-3*(c:ℝ)*j*(2*p+v)/P, j*phaseDiff R P c p 0,?_⟩
  intro i
  unfold phaseDiff phaseBase freq v
  push_cast
  field_simp
  ring

end Niceness.Audit.Upper
