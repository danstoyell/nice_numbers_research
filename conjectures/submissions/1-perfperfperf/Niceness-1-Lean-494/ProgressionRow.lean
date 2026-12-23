import ProgressionMain
import ProgressionShift
import ProgressionStage

/-! # The row bound with a sparse Fourier remainder -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid Upper
open scoped BigOperators Classical

variable {K M D L H R J G : ℕ} [NeZero K] [NeZero M] {τ E : ℝ} {X : ℤ}

structure Setup (K M L H R J G : ℕ) (X : ℤ) (τ E : ℝ) : Prop where
  large : 256 ≤ L
  kl : K ≤ L
  hp : 0 < H
  rp : 0 < R
  jp : 0 < J
  jm : J ≤ M
  gp : 0 < G
  ep : 0 ≤ E
  tp : 0 < τ
  tu : τ ≤ 1
  clean : Clean R J (X/M) E
  target : alternativesAF H (L^2) K 1 (X/M) 0

def price (M K J G s : ℕ) (τ E v z : ℝ) :=
  √((64/τ)^s)*v + 2^s*((s:ℝ)*τ) +
    (1+2^s*(4*K)) * (drift M J G E + 2*J*z)

theorem Setup.target_bound (w : Setup K M L H R J G X τ E)
    (hd : M=K*D) {A : ZMod M → ℂ} (ha : boundedAE A) (hv : varAE 1 A ≤ 4*K)
    {F : ℤ → ℂ} (hf : unitAE F) (l : List (LinkAE (ZMod K)))
    (h : ∀ q ∈ l, Good L H τ (X/M) q) :
    cubeAE R (l.map LinkAE.p) (orbit (slopeAF M X) F A 0) ≤
      price M K J G l.length τ E (main hd A l.length)
        (total R J (X/M) (l.map LinkAE.p) F) := by
  apply (after w.rp w.jp w.jm w.gp w.ep w.clean hf ha 0 (l.map LinkAE.p)).trans
  rw [List.length_map]
  apply add_le_add (main_bound hd w.tp l h ha hv)
  have he := w.ep
  have hn := total_nonneg R J (X/M) (l.map LinkAE.p) F
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv (by positivity))) (by unfold drift;positivity)

def terminal (R H k d : ℕ) := (4:ℝ)^(2^d) * (Many.endpoint k * (4*H/R))

def bill (R H k : ℕ) (τ : ℝ) (l : List WindowAD) :=
  (2:ℝ)^(k+l.length) * (4*(ends l.length H (k*H) + cuts R τ l)/R)
    + terminal R H k l.length

end Niceness.Audit.Progression
