import UpperLayoutPacket
import PairedSlopeOffset
import ManyLocalized

/-! Integer digit scales for the paired square/cube estimate. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 8000

def radius : ℝ := 1-1/100000000000000000000
abbrev step (u : ℕ) := 9000*u
abbrev low (L u : ℕ) := L-100*step u
abbrev base (L u : ℕ) := L-step u
abbrev span (L u j : ℕ) := if j=2 then 101*step u else L+98*step u
abbrev high (L u j : ℕ) := low L u+span L u j
abbrev P (b L u : ℕ) := b^(base L u)
abbrev P₀ (b L u : ℕ) := b^(low L u)
abbrev R (b u : ℕ) := b^(step u)
abbrev H (b u : ℕ) := b^(6300*u)
abbrev Y (b u : ℕ) := b^(7200*u)
abbrev X (b u : ℕ) := b^(10*u)
abbrev count : ℕ := 1000000000000000000000

structure Scale (L u : ℕ) : Prop where
  lower : 10000000000000000000*u ≤ L
  upper : L ≤ 20000000000000000000*u
  up : 0<u

variable {b L u j t a : ℕ}

theorem at_scale (hl : 20000000000000000000 ≤ L) :
    Scale L (L/10000000000000000000) := by
  constructor <;> omega

theorem Scale.room (l : Scale L u) : 1000000*step u ≤ L := by
  have := l.lower;unfold step;omega

theorem Scale.lp (l : Scale L u) : 0<L := by have := l.lower;have := l.up;omega

theorem Scale.total (l : Scale L u) (b : ℕ) : P b L u * R b u = b^L := by
  have := l.room
  rw [P,base,R,← pow_add];congr 1;omega

theorem Scale.period (l : Scale L u) (b : ℕ) : P b L u = (R b u)^99 * P₀ b L u := by
  have := l.room
  rw [P,base,R,P₀,low,← pow_mul,← pow_add];congr 1;omega

theorem Scale.cell (l : Scale L u) (b : ℕ) : Y b u ∣ P₀ b L u := by
  have := l.room
  apply pow_dvd_pow;unfold low step;unfold step at *;omega

theorem Scale.high₂ (l : Scale L u) : high L u 2=L+step u := by
  have := l.room
  simp only [high,span,low,↓reduceIte];omega

theorem Scale.high₃ (l : Scale L u) : high L u 3=2*base L u := by
  have := l.room
  norm_num [high,span,base,low];omega

theorem Scale.levels (l : Scale L u) (j : ℕ) : high L u j ≤ 2*base L u := by
  by_cases e : j=2
  · rw [e,l.high₂]
    have := l.room;unfold base;omega
  have a := l.high₃
  simpa [high,span,e] using a.le

theorem Scale.enough (l : Scale L u) (hb : 1000 ≤ b) :
    (3:ℝ)*((X b u:ℕ):ℝ)^300*((((b^u)^2:ℕ)):ℝ)^20 ≤ H b u := by
  have bp : 0<b := by omega
  have := l.up
  exact_mod_cast (show 3*(X b u)^300*((b^u)^2)^20 ≤ H b u by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ b)))
    rw [X,H,← pow_mul,← pow_mul,← pow_mul,← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right bp (by omega))

structure Pick (L u j a t : ℕ) : Prop extends Scale L u where
  kind : j=2 ∨ j=3
  tp : 0<t
  tu : t≤u
  bottom : low L u ≤ a
  top : a+t ≤ high L u j
  lowerQ : base L u+8980*u ≤ a+t
  short : j=2 → a+t ≤ base L u+9040*u
  upperQ : a+t+1000*step u ≤ 2*base L u

abbrev q (L u a t : ℕ) := a+t-base L u
abbrev Q (b L u a t : ℕ) := b^q L u a t
abbrev U (b L u a t : ℕ) := b^(base L u-q L u a t)

theorem Pick.place (p : Pick L u j a t) (b : ℕ) : b^a*b^t = P b L u*Q b L u a t := by
  have := p.lowerQ
  rw [Q,q,P,← pow_add,← pow_add];congr 1;omega

theorem Pick.kq (p : Pick L u j a t) (b : ℕ) : b^t ∣ Q b L u a t := by
  have := p.lowerQ;have := p.tu
  apply pow_dvd_pow;unfold q;omega

theorem Pick.target (p : Pick L u j a t) (hb : 1000≤b) :
    PairedSlope.Target (X b u:ℕ) (P b L u) (Q b L u a t) (U b L u a t) j := by
  have bp : 0<b := by omega
  have up := p.up
  have l := p.lowerQ
  have h := p.upperQ
  refine ⟨⟨?_,?_,pow_pos bp _,?_⟩,p.kind,?_⟩
  · exact_mod_cast hb.trans (Nat.le_self_pow (by omega : 10*u≠0) b)
  · rw [Q,U,P,← pow_add];congr 1;unfold q;omega
  · exact_mod_cast (show (X b u)^898 ≤ Q b L u a t by
      rw [X,← pow_mul];apply Nat.pow_le_pow_right bp;unfold q;omega)
  intro e
  have := p.short e
  exact_mod_cast (show Q b L u a t ≤ (X b u)^904 by
    rw [X,← pow_mul];apply Nat.pow_le_pow_right bp;unfold q;omega)

theorem Pick.buffer (p : Pick L u j a t) (b : ℕ) : (R b u)^1000 ∣ U b L u a t := by
  have := p.lowerQ
  have := p.upperQ
  rw [R,← pow_mul]
  apply pow_dvd_pow;unfold q;omega

theorem Pick.vertical (p : Pick L u j a t) (b : ℕ) : Q b L u a t ∣ P₀ b L u := by
  have := p.upperQ
  have := p.room
  apply pow_dvd_pow;unfold q low base;unfold base at *;omega

end Niceness.Audit.PairedLayout
