import MiddleGate

/-! The bound needed in the four-window estimate. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real Carry

variable {b t s m n k : ℕ} [NeZero b]
variable {q : ℝ} {P : (Fin b → ℂ) → Prop}

theorem zword_energy [NeZero (b^m)] (hq : 0 < q) (hu : q ≤ 1)
    (hP : Ready t q P) (hs : s ∈ Icc 2 t) (f : ℕ → ℕ → ℂ) (hf : ∀ i a, a < b → ‖f i a‖ ≤ 1)
    (S : Finset ℕ) (hS : S ⊆ range m) (he : ∀ i ∈ S, P (restrict f i))
    (hkn : k*n + 2 ≤ S.card) :
    Dual.cubePower s (zword b m f) ≤ (q^k)^n := by
  have h : 0 < s := by have := (mem_Icc.mp hs).1; omega
  have e := change_model (s := s) (b^m) (fun x => ∏ i ∈ range m, f i (x / b^i % b))
  change Dual.cubePower s (zword b m f) =
    Dual.cubePower s (packet m (restrict (b := b) f)) at e
  rw [e, ← Dual.gowersNorm_pow h, ← pow_mul]
  have bound := hP s hs m (restrict f) (fun i a => hf i _ a.isLt) S hS he
  have hp : 0 ≤ Dual.gowersNorm s (packet m (restrict (b := b) f)) :=
    rpow_nonneg (Dual.cubePower_nonneg h _) _
  have eq : Dual.gowersNorm s (packet m (restrict (b := b) f)) ≤ 1 :=
    bound.trans (pow_le_one₀ hq.le hu)
  exact (pow_le_of_le_one hp eq (by positivity : 2^s ≠ (0:ℕ))).trans
    (bound.trans (pow_le_pow_of_le_one hq.le hu (by omega)))

end Niceness.Audit.Core
