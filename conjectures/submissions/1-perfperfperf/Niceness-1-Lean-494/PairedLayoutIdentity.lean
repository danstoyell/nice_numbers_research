import PairedLayoutFull
import PairedLayoutRows
import PairedLayoutBudget

/-! The exact four-corner factorization with the original sparse digits. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid PairedSlope Many
open scoped Classical ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable {b L u j a t m d k r x s h v : ℕ} [NeZero b] {f : Family b}

def sparse (s : ℕ) (I : Finset (Fin b)) (f : Family b) (P h v x : ℕ) (z : ℤ) :=
  fourAB (factors s I f) ((x:ℤ)+P*z) h v

theorem factors_cap (hf : ∀ i, Contour.Bounded (f i)) (s : ℕ) (I : Finset (Fin b)) :
    unitAE (factors s I f) := by
  intro n
  rw [factors,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _)

theorem sparse_cap (hf : ∀ i, Contour.Bounded (f i)) (s : ℕ) (I : Finset (Fin b))
    (P h v x : ℕ) : unitAE (sparse s I f P h v x) := by
  have hc := factors_cap hf s I
  intro n
  unfold sparse fourAB
  apply bounded_mulAI
  · exact bounded_mulAI (hc _) (by rw [RCLike.norm_conj];exact hc _)
  rw [RCLike.norm_conj]
  exact bounded_mulAI (hc _) (by rw [RCLike.norm_conj];exact hc _)

theorem split_signal (s u : ℕ) (T : Finset (Fin b)) (W E : ℤ → ℂ) (n h v : ℤ) :
    fourAB (signal u s f W E) n h v =
      fourAB (fun y => W y * factors s (strip b s (rootLen b) u \ T) f y) n h v *
      (fourAB E n h v * fourAB (factors s (strip b s (rootLen b) u ∩ T) f) n h v) := by
  let I := strip b s (rootLen b) u
  have e (z : ℤ) : factors s I f z = factors s (I \ T) f z * factors s (I ∩ T) f z := by
    rw [factors,factors,factors,← prod_union (disjoint_sdiff_inter I T),sdiff_union_inter]
  have ht : signal u s f W E = fun z =>
      (W z * factors s (I \ T) f z) * (E z * factors s (I ∩ T) f z) := by
    funext z
    rw [signal,e]
    ring
  rw [ht,four_mul,four_mul E]

theorem Pick.identity (p : Pick (rootLen b) u j a t)
    (g : ZMod (b^t) → ℂ) (hg : boundedAE g)
    (l : List (BandAB (P b (rootLen b) u))) (s : ℕ) (T : Finset (Fin b))
    (W : ℤ → ℂ) (x h v : ℕ) (qh : Q b (rootLen b) u a t ∣ h) (z : ℤ) :
    let M := Q b (rootLen b) u a t
    let N := P b (rootLen b) u
    let I := strip b s (rootLen b) u
    fourAB (signal u s f W (mid b j a t g l)) ((x:ℤ)+N*z) h v =
      fourAB (fun n => W n * factors s (I \ T) f n) ((x:ℤ)+N*z) h v *
      (Upper.nuisance ((rows p g hg l h v).map fun w => w.win x) z *
        Progression.orbit (slopeAF M (numerator j x)) (sparse s (I ∩ T) f N h v x)
          (twinsAG g (intercept j N M (b^t) 0 x) (intercept j N M (b^t) h x)) 0 z) := by
  dsimp only
  have qp : Q b (rootLen b) u a t ∣ P b (rootLen b) u := by
    rw [p.period];exact dvd_mul_of_dvd_right (p.vertical b) _
  rw [split_signal s u T,rows_val,Progression.orbit,add_zero,
    PairedSlope.pair p.kind (pow_pos (NeZero.pos b) _) (p.place b) qp qh]
  simp only [mid,fourAB,sparse,readTarget,map_mul,Complex.conj_conj]
  ring

end Niceness.Audit.PairedLayout
