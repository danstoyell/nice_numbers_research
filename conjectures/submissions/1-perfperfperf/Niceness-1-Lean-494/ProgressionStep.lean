import ProgressionLaw

/-! # A single small simultaneous hit

For an upper relation the small denominator in the target mesh creates
space for the full set of dilations. In every other case use the basic
target mesh, so that multiples of the lower relation are harmless.
-/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {K L W H : ℕ} {α β : ℝ}

def angle (K L : ℕ) (upper : Bool) : ℝ := if upper then 1 / (K*L:ℝ) else 1 / K

structure Step (K L W H : ℕ) (α β : ℝ) (upper : Bool) (t : ℤ) : Prop where
  size : t.natAbs ≤ H
  target : edgeAD (1/((K:ℝ)*(K*L))) (t*α-angle K L upper)
  freeze : edgeAD (2/((W:ℝ)*(K*L))) (t*β)

theorem choose_step (kp : 0 < K) (wp : 0 < W) (hp : 0 < H)
    (large : 256 ≤ L) (kl : K ≤ L) (wl : W ≤ L)
    (test : alternativesAF H (L^2) K W α β) :
    ∃ (upper : Bool) (t : ℤ), Step K L W H α β upper t := by
  have lp : 0 < L := by omega
  have ls : 256 ≤ L^2 := large.trans (Nat.le_self_pow (by decide) _)
  let ρ : ℝ := 1/(128*((L^2:ℕ):ℝ)^3)
  have rc : RoomAF H ((L^2)^9) ρ ((H:ℝ)^2/((L^2:ℕ):ℝ)^40) :=
    roomAF hp ls (by unfold ρ;field_simp;exact le_rfl)
  have small {x : ℕ} (xp : 0 < x) (xl : x ≤ L) : ρ ≤ 1/((x:ℝ)*(K*L)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have a : (x:ℝ)*(K*L) ≤ L*(L*L:ℝ) := by gcongr
    apply a.trans
    push_cast
    have b : (L:ℝ)^3 ≤ (L:ℝ)^6 :=
      pow_le_pow_right₀ (by exact_mod_cast lp) (by decide)
    linarith [show (0:ℝ) ≤ (L:ℝ)^6 by positivity]
  have a := small kp kl
  have b : 2*ρ ≤ 2/((W:ℝ)*(K*L)) := by
    apply (mul_le_mul_of_nonneg_left (small wp wl) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  have basic (ht : safeAF H ((L^2)^9) α β (1/(K:ℝ)) 0 ((H:ℝ)^2/((L^2:ℕ):ℝ)^40)) :
      ∃ (upper : Bool) (t : ℤ), Step K L W H α β upper t := by
    obtain ⟨t,th,p,⟨q,hq⟩⟩ := hitAF rc ht
    rw [sub_zero] at hq
    obtain ⟨m,hm⟩ := p
    exact ⟨false,t,th,⟨m,hm.trans a⟩,q,by linarith [rc.radius]⟩
  rcases test with h|⟨d,hd,h⟩|⟨d,hd,rel,h⟩
  · exact basic (straightAF (scale_testAF ls h) (by simp))
  · apply basic
    simpa only [Int.cast_one] using lower_safeAF kp hd 1 (scale_testAF ls h)
  have hg : 2*|1/(K*L:ℝ)| ≤ d * (2/((W:ℝ)*(K*L))) := by
    rw [abs_of_pos (by positivity : (0:ℝ)<1/(K*L:ℝ))]
    apply le_trans (b:=W*(2/((W:ℝ)*(K*L))))
    · field_simp
      exact le_rfl
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
  obtain ⟨t,th,⟨p,hp'⟩,hq⟩ := upper_hitAF (wp.trans_le hd) rel
    (scale_testAF ls h) rc b hg
  exact ⟨true,t,th,⟨p,hp'.trans a⟩,hq⟩

end Niceness.Audit.Progression
