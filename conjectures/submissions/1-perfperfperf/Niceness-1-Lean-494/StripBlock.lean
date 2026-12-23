import StripPower
import ProgressionFixed

/-! # Lower and upper linear ranges on a strip -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 4000

structure Block where
  start : ℕ
  width : ℕ
  degree : ℕ
  weight : ℤ → ℂ
  cap : ∀ i, ‖weight i‖ ≤ 1

def numerator (j P x : ℕ) : ℤ := j*(P:ℤ)*(x:ℤ)^(j-1)
def intercept (j D x : ℕ) : ℝ := (x:ℝ)^j/D

namespace Block

def top (w : Block) := w.width*w.start

structure Valid (w : Block) (N P R : ℕ) : Prop where
  place : Place R N w.start w.degree
  wp : 0 < w.width
  loc : w.top ∣ P^2 ∨ N^(w.degree-2)*P^2*R^4 ≤ w.start

def digit (w : Block) (n : ℤ) := w.weight (windowAB w.start w.width (n^w.degree))

def beta (w : Block) (P x : ℕ) : ℝ := numerator w.degree P x / w.top

def win (w : Block) (P x : ℕ) : WindowAD where
  width := w.width
  slope := w.width * w.beta P x
  offset := intercept w.degree w.start x
  factor := w.weight
  cap := w.cap

def linear (w : Block) (P x z : ℕ) := (w.win P x).slope * z + (w.win P x).offset
def actual (w : Block) (P x z : ℕ) := ((x:ℝ)+P*z)^w.degree / w.start

variable {w : Block} {P R N x z : ℕ}

theorem linear_eq (hp : 0 < w.width) (P x z : ℕ) :
    w.linear P x z = (w.degree*(x:ℝ)^(w.degree-1)*P*z + (x:ℝ)^w.degree)/w.start := by
  unfold linear win beta numerator top intercept
  simp only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  rw [mul_comm (w.width:ℝ) (w.start:ℝ),←div_div,mul_div_cancel₀ _ (by positivity)]
  ring

theorem exact_low (h : w.Valid N P R) (lo : w.top ∣ P^2) (x z : ℕ) :
    ∃ q : ℤ, w.actual P x z - w.linear P x z - w.width*(q:ℝ) = 0 := by
  have hd : (w.width:ℤ)*w.start ∣ (P:ℤ)^2 := by exact_mod_cast lo
  obtain ⟨q,hq⟩ := dvd_trans hd (power_gapAH h.place.kind x z P)
  have e : ((x:ℝ)+P*z)^w.degree -
      (x^w.degree+w.degree*(x:ℝ)^(w.degree-1)*P*z) = w.width*w.start*(q:ℝ) := by
    exact_mod_cast hq
  refine ⟨q,?_⟩
  rw [linear_eq h.wp,actual,←sub_div,add_comm (_*z:ℝ),e]
  have hp := h.place.dp
  field_simp; ring

end Block
end Niceness.Audit.Strip
