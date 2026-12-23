import ManyPacket
import MiddleDirect

/-!
# Error averaged over the entire list of directions

The last comparison only has to hold on average over the shift pairs.
A uniform estimate for every tuple is unnecessary.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G]

def discrepancy (R : ℕ) : List (LinkAE G) → (ℤ → ℂ) → (G → ℂ) → ℝ
  | [],f,g => max 0 (rawAE R f - ‖meanAE g‖)
  | q::l,f,g => q.p.avg fun a => discrepancy R l (pairAE a f) (diffAE (q.delta a) g)

theorem cube_target (R : ℕ) (l : List (LinkAE G)) (f : ℤ → ℂ) (g : G → ℂ) :
    cubeAE R (l.map LinkAE.p) f ≤ corrAE l g + discrepancy R l f g := by
  induction l generalizing f g with
  | nil =>
    rw [List.map_nil,cubeAE,corrAE,discrepancy]
    linarith [le_max_right 0 (rawAE R f - ‖meanAE g‖)]
  | cons q l ih =>
    rw [List.map_cons,cubeAE,corrAE,discrepancy,←q.p.add]
    exact q.p.mono fun _ _ _ _ => ih _ _

theorem packet_cube {b t m : ℕ} [NeZero b] {κ D : ℝ} {S : Finset (Fin b)}
    {f : Fin b → Fin b → ℂ} (hp : PacketSmall t κ D S f) {g : Carry.Masks b}
    (hg : ∀ i, Contour.Bounded (g i)) (I : Finset ℕ) (hI : I ⊆ range m)
    (hk : κ*b ≤ I.card) (hf : ∀ j ∈ I, ∃ i ∈ S, g j = f i)
    (l : List (LinkAE (Fin (b^m)))) (hl : l ≠ []) (ht : l.length+1 ≤ t) (R : ℕ)
    (F : ℤ → ℂ) :
    cubeAE R (l.map LinkAE.p) F ≤
      √(costAE l) * exp (-D*b)^(2^l.length) + discrepancy R l F (Carry.packet m g) := by
  apply (cube_target R l F (Carry.packet m g)).trans
  apply add_le_add_left
  apply (corr_boundAE _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hs : 2 ≤ l.length+1 := by have := List.length_pos_of_ne_nil hl; omega
  have pos : 0 ≤ Dual.gowersNorm (l.length+1) (Carry.packet m g) :=
    rpow_nonneg (Dual.cubePower_nonneg (by omega) _) _
  rw [Core.power_conversion,←Dual.gowersNorm_pow (by omega),pow_succ (2:ℕ),pow_mul,
    Real.sqrt_sq (pow_nonneg pos _)]
  exact pow_le_pow_left₀ pos (hp _ hs ht m g hg I hI hk hf) _

end Niceness.Audit.Many
