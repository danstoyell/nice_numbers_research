import ProgressionEdge
import ManyTight

/-! # Power windows anywhere in the interior of a square or cube -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset JointHeight AuxNiceness.C3
open scoped Classical
set_option maxRecDepth 4000
set_option exponentiation.threshold 500

variable {R N D j d : ℕ}

structure Place (R N D j : ℕ) : Prop where
  large : 100 ≤ R
  size : R^300 ≤ N
  lo : R^300 ≤ D
  hi : D*R^300 ≤ N^j
  kind : j=2 ∨ j=3

namespace Place

theorem rp (h : Place R N D j) : 0 < R := by have := h.large; omega
theorem np (h : Place R N D j) : 0 < N := lt_of_lt_of_le (pow_pos h.rp _) h.size
theorem dp (h : Place R N D j) : 0 < D := lt_of_lt_of_le (pow_pos h.rp _) h.lo

theorem separated (h : Place R N D j) {q : ℕ} (hp : 0 < q) (hq : (q:ℝ) ≤ (R:ℝ)^122)
    (dp : 0 < d) (du : d ≤ R) :
    ¬ NearInteger (q*((d:ℝ)/D)) ((R:ℝ)^257/(N:ℝ)^j) := by
  have rp := h.rp
  have np := h.np
  have mp := h.dp
  have rt : 1 < R := by have := h.large;omega
  have he : (R:ℝ)^257/(N:ℝ)^j < 1/(D:ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right rt (by decide : 257 < 300)) mp) h.hi)
  have hu : (q:ℝ)*d+1 ≤ D := by
    have hr : (2:ℝ) ≤ R := by exact_mod_cast rt
    have hr' := show 1 ≤ (R:ℝ)^123 from one_le_pow₀ (by linarith)
    have hbound := mul_le_mul hq (Nat.cast_le.mpr du : (d:ℝ) ≤ R)
      (by positivity) (by positivity)
    rw [←pow_succ] at hbound
    change (q:ℝ)*d ≤ (R:ℝ)^123 at hbound
    apply le_trans (b:=(R:ℝ)^124) _ (by exact_mod_cast
      (Nat.pow_le_pow_right rp (by decide : 124 ≤ 300)).trans h.lo)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hr (pow_nonneg (Nat.cast_nonneg (α:=ℝ) R) 123)]
  have hl : (1:ℝ) ≤ (q:ℝ)*d := by exact_mod_cast Nat.mul_pos hp dp
  rintro ⟨p,hp'⟩
  rw [←mul_div_assoc,div_sub' (by positivity),abs_div,Nat.abs_cast] at hp'
  have ha := abs_lt.mp ((div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<D)).mp (hp'.trans_lt he))
  rcases lt_or_ge p 1 with hl'|hu'
  · have hn : (p:ℝ) ≤ 0 := by exact_mod_cast (show p ≤ 0 by omega)
    nlinarith
  · have hn : (1:ℝ) ≤ p := by exact_mod_cast hu'
    nlinarith


theorem shifted (h : Place R N D j) (dp : 0 < d) (du : d ≤ R) (a : ℝ) :
    ‖∑ i ∈ range N, turnZ (d * (((i:ℝ)+a)^j/D))‖ ≤ (N:ℝ)/R := by
  have rp := h.rp
  have hr : (100:ℝ) ≤ R := by exact_mod_cast h.large
  have hn : (R:ℝ)^200 ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right rp (by decide : 200 ≤ 300)).trans h.size
  by_contra! hx
  rw [div_lt_iff₀ (by positivity),mul_comm] at hx
  rcases h.kind with rfl|rfl
  · have he (i : ℕ) : d * (((i:ℝ)+a)^2/D) = Many.poly 0 (d/D) (2*a*d/D) (a^2*d/D) i := by
      unfold Many.poly; ring
    simp only [he] at hx
    obtain ⟨q,hp,hq,hc,_⟩ := Many.cubic_nonlin hr hn
      (a:=0) (c:=d/D) (d:=2*a*d/D) (u:=a^2*d/D) hx.le
    exact h.separated hp hq dp du hc
  · have he (i : ℕ) : d * (((i:ℝ)+a)^3/D) =
        Many.poly (d/D) (3*a*d/D) (3*a^2*d/D) (a^3*d/D) i := by
      unfold Many.poly; ring
    simp only [he] at hx
    obtain ⟨q,hp,hq,_,ha⟩ := Many.cubic_nonlin hr hn
      (a:=d/D) (c:=3*a*d/D) (d:=3*a^2*d/D) (u:=a^3*d/D) hx.le
    exact h.separated hp hq dp du ha

theorem edge (h : Place R N D j) {τ : ℝ} (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128) (a : ℝ) :
    ((Progression.edgeSet N τ (fun i => ((i:ℝ)+a)^j/D)).card:ℝ) ≤ 1024*τ*N :=
  Progression.edge h.rp ht hu fun _ dp du => h.shifted dp du a

end Place
end Niceness.Audit.Strip
