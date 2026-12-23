import ParticleCubic
import ManyFour
import PairedLayoutF

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid Many
open scoped Classical ComplexConjugate

variable {b s R P L u U : ℕ} [NeZero b] {I : Finset (Fin b)}

def liftMask (f : Fin b → ℂ) (d : ℕ) :=
  f ((ZMod.finEquiv b).symm (d:ZMod b))

theorem get_eq (b : ℕ) [NeZero b] (f : Fin b → ℂ) (x : ℝ) :
    get b (liftMask f) x = f ((ZMod.finEquiv b).symm (⌊x⌋ : ZMod b)) := by
  have h : 0 ≤ floorAD b x := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne b)
  rw [get,liftMask,← Int.cast_natCast,Int.toNat_of_nonneg h,floorAD]
  simp [Int.emod_def]

def values (f : Family b) (I : Finset (Fin b)) (i : Vertex × I) :=
  liftMask (masks f I i)

def input (s : ℕ) (P : ℕ) (h v : ℤ) (I : Finset (Fin b)) (x : ℕ) (i : Vertex × I) (z : ℤ) :=
  (copies b s x P h v I i).eval (z:ℝ)

theorem caps {f : Family b} (hf : ∀ i, Contour.Bounded (f i)) (I : Finset (Fin b))
    (i : Vertex × I) (d : ℕ) : ‖values f I i d‖ ≤ 1 := by
  unfold values liftMask masks signed
  split
  · exact hf _ _
  rw [RCLike.norm_conj]
  exact hf _ _

theorem four (f : Family b) (s P : ℕ) (h v : ℤ) (I : Finset (Fin b)) (x : ℕ) (z : ℤ) :
    fourAB (factors s I f) ((x:ℤ)+P*z) h v =
      rawGroup b (values f I) (input s P h v I x) z := by
  have e := four_factors s x P h v z I f (fun _ => 1)
  simp only [one_mul,fourAB,map_one,mul_one] at e
  apply e.trans
  unfold rawGroup values input
  simp_rw [get_eq]
  rfl

theorem input_eq (hI : I ⊆ PairedLayout.strip b s L u) (h v : ℤ) (x P : ℕ)
    (i : Vertex × I) (z : ℤ) :
    input s P h v I x i z =
      ((x:ℝ)+(move h v i.1:ℝ)+P*(z:ℝ))^3 / ((b^(place s i.2.val):ℕ):ℝ) := by
  have he := (PairedLayout.strip_mem (hI i.2.property)).1
  unfold input copies argument
  rw [input_eval,he]
  push_cast
  rfl

end Niceness.Audit.Particle
