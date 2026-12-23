import ManyLocalized

/-! # Digit positions for each interior strip estimate -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many
open scoped Classical

abbrev step (u : ℕ) := 9000*u
abbrev low (L u p j : ℕ) := (j-2)*L + 2*p + 4*step u
abbrev high (L u p j : ℕ) := (j-1)*L + p + 4*step u
abbrev R (b u : ℕ) := b^(step u)
abbrev H (b u : ℕ) := b^(6300*u)
abbrev T (b a t : ℕ) := b^t*b^a

structure Scale (L u p : ℕ) : Prop where
  up : 0<u
  left : 1000*step u ≤ p
  right : p+1004*step u ≤ L

structure Pick (L u p j a t : ℕ) : Prop extends Scale L u p where
  kind : j=2 ∨ j=3
  tp : 0<t
  tu : t≤u
  loc : (p+90*step u ≤ a ∧ a+t+100*step u ≤ 2*p) ∨
    (low L u p j+90*step u ≤ a ∧ a+t+100*step u ≤ (j-1)*L+p)
  lower : p+100*step u ≤ a+t
  upper : a+t+100*step u ≤ (j-1)*L+p

def region (b s L u p : ℕ) := (univ : Finset (Fin b)).filter fun i =>
  2*p ≤ place s i ∧ place s i < low L u p (exponent s i)

def Prior (x : ℝ) (L u p : ℕ) : Prop :=
  ∀ j d : ℕ, (j=2 ∨ j=3) → 2*p ≤ d → d < low L u p j →
    x ≤ ((d:ℝ)+1)/L ∧ ((d:ℝ)+1)/L ≤ j-x

variable {L u p j a t s b : ℕ} {x : ℝ} {i : Fin b}

theorem region_mem (hi : i ∈ region b s L u p) :
    2*p ≤ place s i ∧ place s i < low L u p (exponent s i) :=
  (mem_filter.mp hi).2

theorem Prior.prior (h : Prior x (rootLen b) u p) (hi : i ∈ region b s (rootLen b) u p) :
    middle x b s i := by
  obtain ⟨lo,up⟩ := region_mem hi
  obtain ⟨a,c⟩ := h _ _ (exponent_cases s i) lo up
  have he : place s i ∉ stripOutside (rootLen b) (exponent s i) x :=
    fun hi => ((mem_filter.mp hi).2).elim (not_lt_of_ge a) (not_lt_of_ge c)
  unfold middle
  unfold place exponent at he
  split_ifs at * <;> assumption

theorem Scale.lp (l : Scale L u p) : 0<L := by
  have := l.right
  have := l.up
  unfold step at *
  omega

theorem Scale.sp (l : Scale L u p) : 0<step u := by
  have := l.up
  unfold step
  omega

theorem Scale.cut (l : Scale L u p) (hj : j=2 ∨ j=3) :
    low L u p j + 1000*step u ≤ high L u p j := by
  have := l.right
  rcases hj with rfl|rfl <;> norm_num [low,high] <;> omega

theorem Scale.large (l : Scale L u p) (hb : 1000 ≤ b) : 1000 ≤ R b u :=
  hb.trans (Nat.le_self_pow l.sp.ne' _)

theorem Scale.root (l : Scale L u p) (bp : 0<b) : b^p * R b u ^ 4 ≤ b^L := by
  have := l.right
  rw [R,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right bp (by omega)

theorem Pick.bottom (w : Pick L u p j a t) : p ≤ a := by
  have h := w.lower
  have := w.tu
  unfold step at h
  omega

theorem Pick.band (w : Pick L u p j a t) :
    (p ≤ a ∧ a+t ≤ 2*p) ∨ (low L u p j ≤ a ∧ a+t ≤ high L u p j) := by
  rcases w.loc with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact Or.inl ⟨by omega,by omega⟩
  unfold high
  exact Or.inr ⟨by omega,by omega⟩

end Niceness.Audit.StripLayout
