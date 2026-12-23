import MixingRange
import PermCode
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

def symbol (b : ℕ) (q x : ℝ) : ℤ := round (offset q x * b)
def symAt (b : ℕ) (q : ℝ) (u : Fraction) (i : ℕ) := symbol b q (freq u*b^i)

theorem sym_range {b : ℕ} (hb : 2 ≤ b) (q x : ℝ) :
    symbol b q x ∈ Icc (-(b:ℤ)) b := by
  have ht : |offset q x| ≤ 1/2 := abs_sub_round _
  have he : |offset q x * b - (symbol b q x:ℝ)| ≤ 1/2 := abs_sub_round _
  have hs : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hv : |offset q x*b| ≤ (1/2:ℝ)*b := by
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  have hx : |(symbol b q x:ℝ)| ≤ (b:ℝ) := by
    rw [abs_le] at he hv ⊢; constructor <;> linarith
  exact mem_Icc.mpr (by exact_mod_cast abs_le.mp hx)

theorem noise_of_symbol {b : ℕ} {q x : ℝ} (hs : symbol b q x ≠ 0) : Noise b q x := by
  by_contra h
  have hm : |offset q x*b| < 1/2 := by rw [abs_mul,Nat.abs_cast]; exact lt_of_not_ge h
  exact hs (round_eq_zero_iff.mpr ⟨(abs_lt.mp hm).1.le,(abs_lt.mp hm).2⟩)

theorem unroll_symbols {b : ℕ} {q : ℝ} (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a)
    (u v : Fraction) (s ℓ : ℕ) (he : ∀ i < ℓ, symAt b q u (s+i) = symAt b q v (s+i)) :
    offset q (freq u*b^(s+ℓ)) - offset q (freq v*b^(s+ℓ)) =
      (offset q (freq u*b^s) - offset q (freq v*b^s)) * (b:ℝ)^ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    specialize ih (fun i hi => he i (by omega))
    specialize he ℓ (by omega)
    simp only [symAt,symbol] at he
    rw [← Nat.add_assoc,pow_succ,← mul_assoc,← mul_assoc,recurrence hq,recurrence hq,
        he,sub_sub_sub_cancel_right, ← sub_mul, ih, pow_succ, mul_assoc]

theorem decode {p : Params} {b : ℕ} {q : ℝ} (hf : b ∈ powTwoFamily)
    (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a) {u v : Fraction} (hu : u ∈ fractions p b)
    (hv : v ∈ fractions p b) (s ℓ : ℕ) (hℓ : height p b ^ 2 < b^ℓ)
    (he : ∀ i < ℓ, symAt b q u (s+i) = symAt b q v (s+i)) : u = v := by
  have hrel := unroll_symbols hq u v s ℓ he
  by_cases h : ∃ i : ℤ, freq u - freq v = i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hu1,hu2,_,_,hu3,hu4⟩ := fraction_props hf hu
    obtain ⟨hv1,hv2,_,_,hv3,hv4⟩ := fraction_props hf hv
    have h1 : (-1:ℝ) < i := by linarith
    have h2 : (i:ℝ) < 1 := by linarith
    have : (-1:ℤ) < i := by exact_mod_cast h1
    have : i < 1 := by exact_mod_cast h2
    rw [show i = 0 by omega,Int.cast_zero] at hi
    exact reduced_unique hu1 hv1 hu2 hv2 (sub_eq_zero.mp hi)
  have hlow := spaced_gap (spaced_sub hf hu hv h) s
    (round (freq u*b^s-q) - round (freq v*b^s-q))
  let x := offset q (freq u*b^s) - offset q (freq v*b^s)
  have hlow' : 1 ≤ (↑(height p b ^ 2 : ℕ):ℝ) * |x| := by
    convert hlow using 3
    unfold x offset
    push_cast; ring
  have hhi : |x| * (b:ℝ)^ℓ ≤ 1 := by
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^ℓ),← abs_mul,← hrel]
    apply (abs_sub _ _).trans
    exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)
  have hpos : 0 < |x| := by
    by_contra! h0
    rw [le_antisymm h0 (abs_nonneg _),mul_zero] at hlow'
    norm_num at hlow'
  have hc : (↑(height p b ^ 2 : ℕ):ℝ) < (b:ℝ)^ℓ := by exact_mod_cast hℓ
  linarith [mul_lt_mul_of_pos_right hc hpos]

end Niceness.Audit.Joint.Perm
