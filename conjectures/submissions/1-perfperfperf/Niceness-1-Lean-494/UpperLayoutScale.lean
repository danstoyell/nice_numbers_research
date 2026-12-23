import AuxSelection
import UpperBand
import ManyWindows

/-!
# Digit ranges for an upper cube target

The first interval of cubic digits crosses the square low cutoff. It
is treated by the smoothed factor F. Only the remaining digits enter
the two lists of consecutive blocks below.
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

abbrev bottom (L g : ℕ) := L-20*g
abbrev cubeStart (L g : ℕ) := L+3*g
abbrev squareDigits (g : ℕ) := 220*g
abbrev cubeDigits (L g : ℕ) := L+197*g
abbrev period (b L g : ℕ) := b^(bottom L g)
abbrev width (b L g : ℕ) := b^(L-230*g)
abbrev count : ℕ := 500000000
abbrev order : ℕ := 4*count+2
def radius : ℝ := 1/500000000

structure Scale (L g t : ℕ) : Prop where
  room : 20230*g ≤ L
  enough : L ≤ 400000000*t
  grid : 1000*t ≤ g
  tp : 0 < t

variable {b L g t j : ℕ}

theorem at_scale (hl : 1000000000 ≤ L) :
    Scale L (L/100000) (L/100000/1000) := by
  constructor <;> omega

theorem Scale.gp (h : Scale L g t) : 0<g := by have := h.grid;have := h.tp;omega
theorem Scale.lp (h : Scale L g t) : 0<L := by have := h.room;have := h.gp;omega

theorem Scale.total (h : Scale L g t) (b : ℕ) : period b L g * (b^g)^20 = b^L := by
  have := h.room
  rw [period,bottom,← pow_mul,← pow_add]
  congr 1;omega

theorem Scale.base (h : Scale L g t) (b : ℕ) : period b L g = width b L g * (b^g)^210 := by
  have := h.room
  rw [width,period,bottom,← pow_mul,← pow_add]
  congr 1;omega

theorem Scale.divides (h : Scale L g t) (b : ℕ) : (b^g)^185 ∣ width b L g := by
  have := h.room
  rw [width,← pow_mul]
  apply pow_dvd_pow; omega

theorem Scale.wide (h : Scale L g t) (hb : 0<b) : (b^g)^20000 ≤ width b L g := by
  have := h.room
  rw [width,← pow_mul]
  apply Nat.pow_le_pow_right hb;omega

theorem Scale.ceiling (h : Scale L g t) (hb : 0<b) : (b^t)^1000 ≤ b^g := by
  rw [← pow_mul,mul_comm t]
  exact Nat.pow_le_pow_right hb h.grid

def indices (L g t : ℕ) :=
  (piecesAI (squareDigits g) t).disjSum (piecesAI (cubeDigits L g) t)

def others (L g t j : ℕ) := (indices L g t).erase (.inr j)

theorem Scale.bands (h : Scale L g t) : (indices L g t).card ≤ count := by
  rw [indices,card_disjSum,piecesAI,piecesAI,card_range,card_range]
  have hp := h.tp
  have a : (squareDigits g+t-1)/t < 20000000 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    unfold squareDigits
    have := h.room;have := h.enough;omega
  have c : (cubeDigits L g+t-1)/t < 480000000 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    unfold cubeDigits
    have := h.room;have := h.enough;omega
  unfold count
  omega

theorem Scale.number (h : Scale L g t) (j : ℕ) :
    0 < (others L g t j).card ∧ 4*(others L g t j).card+2 ≤ order := by
  have c : (others L g t j).card ≤ count := card_erase_le.trans h.bands
  refine ⟨card_pos.mpr ⟨Sum.inl 0,mem_erase.mpr ⟨by simp,?_⟩⟩,?_⟩
  · rw [indices,inl_mem_disjSum,pieceAI h.tp]
    unfold squareDigits;have := h.gp;omega
  unfold order;omega

abbrev digits (L g t j : ℕ) := lenAI (cubeDigits L g) t j
abbrev start (L g t j : ℕ) := cubeStart L g + j*t
abbrev top (L g t j : ℕ) := start L g t j + digits L g t j

structure Pick (L g t j : ℕ) : Prop extends Scale L g t where
  piece : j ∈ piecesAI (cubeDigits L g) t
  lower : 2*L ≤ top L g t j+2*t
  upper : top L g t j ≤ 2*L+2*t

theorem Pick.window (h : Pick L g t j) (hb : 1000≤b) :
    UpperSlope.Window (b^t:ℕ) (period b L g) (b^top L g t j) ((b^g)^20) := by
  have bp : 0<b := by omega
  have tp := h.tp
  have hg := h.grid
  have lo := h.lower
  have hi := h.upper
  have e : period b L g ^ 2 * ((b^g)^20)^2 = b^(2*L) := by
    rw [← mul_pow,h.toScale.total,← pow_mul,mul_comm L]
  refine ⟨by exact_mod_cast hb.trans (Nat.le_self_pow tp.ne' b),?_,
    pow_pos bp _,pow_pos bp _,?_,?_⟩
  · exact_mod_cast (show (b^t)^500 ≤ (b^g)^20 by
      rw [← pow_mul,← pow_mul];exact Nat.pow_le_pow_right bp (by omega))
  · exact_mod_cast (show b^top L g t j ≤ (b^t)^2*period b L g ^ 2*((b^g)^20)^2 by
      rw [mul_assoc,e,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right bp (by omega))
  exact_mod_cast (show period b L g ^ 2*((b^g)^20)^2 ≤ (b^t)^2*b^top L g t j by
    rw [e,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right bp (by omega))

end Niceness.Audit.UpperLayout
