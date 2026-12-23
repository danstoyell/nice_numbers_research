import PairedLayoutIdentity

/-! The precise sparse cancellation input for the paired layout. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid Many PairedSlope Progression
open scoped Classical

variable {b L u j a t s r : ℕ} [NeZero b]

def Cancel (s u j a t r : ℕ) (T : Finset (Fin b)) (f : Family b) (τ : ℝ) :=
  let L := rootLen b
  let M := Q b L u a t
  let N := P b L u
  let I := strip b s L u ∩ T
  ∀ n ≤ count, ∀ d ∈ range (R b u^5), 0<d → ∀ v ∈ range (Y b u), H b u ≤ v →
    ∀ A ⊆ range N,
      Cancellation (b^t) (b^u) (H b u) (R b u) ((b^t)^4) (depth r+n) τ A
        (fun x => numerator j x/(M:ℝ)) (sparse s I f N (P₀ b L u*d) v)
        (N*(1/((b^t:ℕ):ℝ)^8))

abbrev order (r : ℕ) := depth r + count + 2

omit [NeZero b] in
theorem Pick.offsets (p : Pick L u j a t) (hb : 1000 ≤ b) {d : ℕ}
    (hd : d ∈ range (R b u^5)) (dp : 0<d) :
    ∃ φ, Upper.ArcBound (P b L u) (b^t) φ ∧
      Upper.Offset (P b L u) (b^t)
        (intercept j (P b L u) (Q b L u a t) (b^t) 0)
        (intercept j (P b L u) (Q b L u a t) (b^t) (P₀ b L u*d)) φ := by
  have bp : 0<b := by omega
  have rp : 0<R b u := by unfold R;positivity
  have t₀ := p.tu
  have tk : b^t ≤ R b u := Nat.pow_le_pow_right bp (by unfold step;omega)
  have qp := (p.target hb).qp
  apply (p.target hb).relative (p.period b) _ (by positivity) dp
  · exact (Nat.pow_le_pow_left tk _).trans ((Nat.pow_le_pow_right rp (by decide : 60 ≤ 200)).trans
      (p.wide bp))
  · apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ qp)
    have rl : 3 ≤ R b u := le_trans (by decide) (p.large hb)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mem_range.mp hd) (by positivity))
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul rl (Nat.pow_le_pow_left tk _))).trans
      ((show R b u*R b u^8*R b u^5=R b u^14 by ring).le.trans
       (Nat.pow_le_pow_right rp (by decide)))
  rw [← pow_mul]
  exact dvd_trans (pow_dvd_pow _ (by decide)) (p.buffer b)

end Niceness.Audit.PairedLayout
