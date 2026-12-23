import ParticleMass
import AuxWindowRemoval

noncomputable section
namespace Niceness.Audit.Particle
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {b J M s U i : ℕ} {f : ℕ → ℂ} {x : ℝ}

def get (b : ℕ) (f : ℕ → ℂ) (x : ℝ) := f (floorAD b x).toNat
def soft (J b : ℕ) (f : ℕ → ℂ) (x : ℝ) :=
  blurX (J*b) (J*b) (sample J f) (x/b)

theorem cap (jp : 0<J) (bp : 0<b) (hf : ∀ i, ‖f i‖ ≤ 1) (x : ℝ) :
    ‖soft J b f x‖ ≤ 1 :=
  capX (Nat.mul_pos jp bp) (Nat.mul_pos jp bp) le_rfl (fun _ _ => hf _) _

theorem sample_eq (jp : 0<J) (hi : i<J*b) :
    sample J f i = get b f (i/(J:ℝ)) := by
  have d : i/J < b := by rw [Nat.div_lt_iff_lt_mul jp,mul_comm]; exact hi
  rw [sample,get,floorAD,Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_ediv,
    ← Int.natCast_mod,Nat.mod_eq_of_lt d,Int.toNat_natCast]

theorem agrees (jp : 0<J) (bp : 0<b) (up : 0<U) (hi : i<J*b)
    (hx : ¬ edgeAD (1/U) x) (p : ℤ)
    (e : |i/((J*b:ℕ):ℝ)-x/b-p| ≤ 1/(b*U:ℝ)) :
    sample J f i = get b f x := by
  rw [sample_eq jp hi,get,get]
  congr 2
  apply stableAD (p:=p) _ hx
  rw [show i/(J:ℝ)-x-b*p = (b:ℝ)*(i/((J*b:ℕ):ℝ)-x/b-p) by
    push_cast;field_simp,abs_mul,abs_of_pos (by positivity : (0:ℝ)<b)]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans_eq (by field_simp)
 
end Niceness.Audit.Particle
