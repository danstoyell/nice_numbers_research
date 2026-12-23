import ParticleCopies

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid Many PairedLayout
open scoped Classical ComplexConjugate

variable {b s L u : ℕ} [NeZero b] {I : Finset (Fin b)} {S : Finset ℕ}

theorem range_low (bp : 0<b) {i : Fin b} (hi : i ∈ strip b s L u) :
    (P b L u)^2 ≤ b^(place s i) := by
  rw [P,← pow_mul,mul_comm (base L u)]
  exact Nat.pow_le_pow_right bp (strip_mem hi).2.1

theorem range_high (bp : 0<b) {i : Fin b} (hi : i ∈ strip b s L u) :
    b^(place s i) ≤ (P b L u*(R b u)^2)^2 := by
  rw [P,R,← pow_mul,← pow_add,← pow_mul]
  have := (strip_mem hi).2.2
  apply Nat.pow_le_pow_right bp
  unfold base
  omega

theorem edges (l : Scale L u) (hb : 1000 ≤ b)
    (hs : S ⊆ range (P b L u)) (hI : I ⊆ strip b s L u) (h v : ℤ) :
    Edges (b^(4500*u)) (R b u) (P b L u) S (input s (P b L u) h v I) := by
  have bp : 0 < b := by omega
  have room := l.room
  have up := l.up
  have large : 32 ≤ R b u :=
    le_trans (by omega : 32 ≤ b) (Nat.le_self_pow (by unfold step; omega) _)
  have wide : (R b u)^200 ≤ P b L u := by
    rw [R,P,← pow_mul]
    apply Nat.pow_le_pow_right bp
    unfold base;omega
  have ub : 128 ≤ b^(4500*u) := le_trans (by omega : 128≤b) (Nat.le_self_pow (by omega) _)
  have ur : b^(4500*u) ≤ R b u := Nat.pow_le_pow_right bp (by unfold step; omega)
  intro i
  simp_rw [input_eq hI]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sum_nonneg fun _ _ => by
    unfold boundary;split <;> norm_num)).trans
    (one_edge large wide (range_low bp (hI i.2.property))
      (range_high bp (hI i.2.property)) ub ur _)

end Niceness.Audit.Particle
