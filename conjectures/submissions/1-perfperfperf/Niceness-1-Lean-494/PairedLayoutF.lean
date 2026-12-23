import PairedLayoutScale
import ManyCorners

/-! The upper cubic strip, with its original addresses. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
set_option maxRecDepth 8000

variable {b L u j t a s : ℕ}

def strip (b s L u : ℕ) : Finset (Fin b) :=
  univ.filter fun i => s+2*base L u ≤ i.val ∧ i.val < s+2*L+step u

theorem strip_mem {i : Fin b} (hi : i ∈ strip b s L u) :
    exponent s i = 3 ∧ 2*base L u ≤ place s i ∧ place s i < 2*L+step u := by
  have := (mem_filter.mp hi).2
  simp only [place,exponent,ite_eq_right (by omega : ¬ i.val < s)]
  exact ⟨trivial,by omega,by omega⟩

theorem Scale.prior (l : Scale (rootLen b) u) {i : Fin b} (hi : i ∈ strip b s (rootLen b) u) :
    Many.upper UpperLayout.radius b s i := by
  obtain ⟨a,c⟩ := (mem_filter.mp hi).2
  have : 2*rootLen b ≤ i.val-s+2*step u := by unfold base at a;omega
  have e : (rootLen b:ℝ)*2 ≤ ((i.val-s:ℕ):ℝ)+2*step u := by
    rw [mul_comm];exact_mod_cast this
  have y : ((i.val-s:ℕ):ℝ)+1 ≤ 2*rootLen b+step u := by
    exact_mod_cast (show i.val-s+1 ≤ 2*rootLen b+step u by omega)
  have r : (10000000000:ℝ)*step u ≤ rootLen b := by
    exact_mod_cast (show 10000000000*step u ≤ rootLen b by
      have := l.lower;unfold step;omega)
  have p : 0<(rootLen b:ℝ) := by exact_mod_cast l.lp
  refine ⟨by omega,?_⟩
  unfold UpperLayout.radius
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [e,y,r,p]

variable [NeZero b] {f : Family b}

theorem digit_value (x : ℕ) :
    ((ZMod.finEquiv b).symm (x : ZMod b)).val = x%b := by
  rw [← ZMod.val_natCast b x]
  cases b with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n => rfl

theorem actual_digit (hf : ∀ i, Contour.Bounded (f i)) (n : ℕ) (i : Fin b)
    (h : s ≤ i.val) :
    f i (readDigit b (argument b s 0 1 i) n) =
      (Core.weights s f hf).f (i.val-s) (AuxNiceness.dig b (n^3) (i.val-s)) := by
  rw [argument,input_read]
  simp only [Core.weights,Core.extend]
  simp only [place,exponent,ite_eq_right (not_lt.mpr h),one_mul,zero_add,Nat.add_sub_of_le h,
    dite_eq_left i.isLt,Fin.eta,← Nat.cast_pow,← Int.natCast_ediv,Int.cast_natCast]
  apply congrArg (f i)
  apply Fin.ext
  simp only [digit_value,AuxNiceness.dig,Nat.mod_mod]

theorem Scale.factor_eq (l : Scale (rootLen b) u) (hf : ∀ i, Contour.Bounded (f i))
    (pow : b ∈ powTwoFamily) (hs : (band b s).Nonempty) (n : ℕ) :
    factors s (strip b s (rootLen b) u) f n =
      rawAI b (2*base (rootLen b) u) (3*step u) 3 n (Core.weights s f hf) := by
  obtain ⟨m,hm⟩ := hs
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
  have h := Joint.legal_bands pow h₁
  dsimp only at h
  have := l.room
  have := l.up
  have z : s+2*rootLen b+step u ≤ b := by unfold step at *;omega
  have e : 2*base (rootLen b) u + 3*step u = 2*rootLen b+step u := by unfold base;omega
  unfold factors rawAI
  apply prod_bij (fun i _ => i.val-(s+2*base (rootLen b) u))
  · intro i hi
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  · intro i hi j hj eq
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact Fin.ext (by omega)
  · intro k hk
    rw [mem_range] at hk
    let i : Fin b := ⟨s+2*base (rootLen b) u+k,by omega⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> dsimp only [i] <;> omega
  intro i hi
  have := (mem_filter.mp hi).2
  rw [actual_digit hf n i (s:=s) (by omega),
    show 2*base (rootLen b) u+(i.val-(s+2*base (rootLen b) u))=i.val-s by omega]

end Niceness.Audit.PairedLayout
