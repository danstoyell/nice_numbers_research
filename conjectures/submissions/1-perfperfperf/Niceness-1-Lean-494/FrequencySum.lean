import Diagonal
/-!
# Expressing the remainder as permutation Fourier coefficients
The weights from the two actual cores are discarded only after summing
all residual orders for each fixed frequency pair.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Finset

def wave (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_re (x : ℝ) : (wave x).re = Real.cos (2*Real.pi*x) := by
  simp [wave, Complex.exp_re]

theorem wave_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, wave_add, ih]

def phasePair (r : FreqPair) (z : ℕ × ℕ) : ℝ :=
  freq r.1 * z.1 + freq r.2 * z.2

theorem term_wave (y z : ℕ × ℕ) (r : FreqPair) :
    term y z r = (wave (phasePair r y) * wave (-phasePair r z)).re := by
  rw [← wave_add, wave_re, phasePair, phasePair, term]
  congr 2
  ring

def phaseAt {p : Params} {b n : ℕ} (r : FreqPair) : Positions p b n → ℝ :=
  Sum.elim (fun i => freq r.1 * (b:ℝ)^i.val) (fun i => freq r.2 * (b:ℝ)^i.val)

theorem phase_pair_sum {p : Params} {b n : ℕ} (r : FreqPair) (w : Positions p b n → Fin b) :
    phasePair r (asPair p b n w) =
      ∑ i : Positions p b n, phaseAt (p := p) (n := n) (b := b) r i * (w i).val := by
  rw [phasePair, Fintype.sum_sum_type]
  simp only [asPair, unpack, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd, finFunctionFinEquiv_apply,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_sum, phaseAt, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

def tone (p : Params) (b n : ℕ) (t : Target b) (r : FreqPair)
    (i : Positions p b n) (a : Completion.Tokens (residual p b n t)) : ℂ :=
  wave (-(phaseAt (p := p) (b := b) (n := n) r i * a.1.val))

def fourierSum (p : Params) (b n : ℕ) (t : Target b) (r : FreqPair) : ℂ :=
  ∑ e : Orders p b n t, ∏ i, tone p b n t r i (e i)

theorem fourier_identity (p : Params) (b n : ℕ) (t : Target b) (r : FreqPair) :
    (∑ e : Orders p b n t, term (center p b n) (asPair p b n (readOrder e)) r) =
      (wave (phasePair r (center p b n)) * fourierSum p b n t r).re := by
  rw [fourierSum, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [term_wave, phase_pair_sum, ← sum_neg_distrib, wave_sum]
  rfl

theorem error_by_fourier (p : Params) (b n : ℕ) (t : Target b) :
    |realError p b n t| ≤ ∑ r ∈ offDiagonal p b, ‖fourierSum p b n t r‖ := by
  unfold realError
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [fourier_identity]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, wave_norm, one_mul])

theorem unit_frequency_estimate {p : Params} {b n : ℕ} {t : Target b}
    (hb : 6 ≤ b) (he : Even b) (hh : b-1 ≤ height p b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    (hs : (∑ r ∈ offDiagonal p b, ‖fourierSum p b n t r‖) ≤ Fintype.card (Orders p b n t)) :
    5 * |tokenSum p b n t - mainPerInjection b (exteriorSize p b)| ≤
      mainPerInjection b (exteriorSize p b) := by
  rw [order_card (by omega) he hn hr hz] at hs
  exact mixing_of_error hb he hh hn hr hz ((error_by_fourier p b n t).trans hs)

end Niceness.Audit.Joint
