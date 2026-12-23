import WeylMasks
import LowSieve

/-!
# Imposing the sieve congruence by additive characters

Orthogonality leaves only the cost of the number of allowed residues.
We bound this by b. The factor b² between the interval and |A b| will be
paid once, at the end.
-/

namespace Niceness.Audit.Weyl
open Finset
open Niceness.C3 (turnZ turn_norm rootZ root_period root_orthogonal)
noncomputable section
variable {b D N a : ℕ} {F : ℕ → ℂ} {E : ℝ}

theorem root_as_phase (hd : 0 < D) (n i : ℕ) :
    rootZ D ^ (n%D*i) = turnZ ((i/(D:ℝ))*n) := by
  rw [pow_mul,root_period hd,← pow_mul,rootZ,← Complex.exp_nat_mul,turnZ]
  push_cast
  congr 1
  ring

theorem residue_bound (hd : 0 < D) (ha : a < D)
    (h : ∀ α : ℝ, ‖∑ n ∈ range N, F n * turnZ (α*n)‖ ≤ E) :
    ‖∑ n ∈ range N, if n%D = a then F n else 0‖ ≤ E := by
  let w := fun i => (starRingEnd ℂ) (rootZ D ^ (a*i))
  have hw (i : ℕ) : ‖w i‖ = 1 := by
    have t := root_as_phase hd a i
    rw [Nat.mod_eq_of_lt ha] at t
    rw [show w i = _ from rfl,Complex.norm_conj,t,turn_norm]
  have id : (D:ℂ) * (∑ n ∈ range N, if n%D = a then F n else 0) =
      ∑ i ∈ range D, (∑ n ∈ range N, F n * turnZ ((i/(D:ℝ))*n)) * w i := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm (s:=range D)]
    apply sum_congr rfl
    intro n _
    simp only [← root_as_phase hd,mul_assoc,← mul_sum,w]
    rw [root_orthogonal hd (Nat.mod_lt n hd) ha]
    split <;> simp [mul_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ) by positivity)
  rw [← Complex.norm_natCast D,← norm_mul,id,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,hw,mul_one]
  simpa [nsmul_eq_mul] using sum_le_card_nsmul (range D)
    (fun i => ‖∑ n ∈ range N, F n * turnZ ((i/(D:ℝ))*n)‖) E (fun i _ => h _)

theorem periodic_filter (hd : 0 < D) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ α : ℝ, ‖∑ n ∈ range N, F n * turnZ (α*n)‖ ≤ E) :
    ‖∑ n ∈ range N, if P (n%D) then F n else 0‖ ≤ D*E := by
  let g := fun a n => if P a then (if n%D = a then F n else 0) else 0
  have id : (∑ n ∈ range N, if P (n%D) then F n else 0) =
      ∑ a ∈ range D, ∑ n ∈ range N, g a n := by
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    rw [sum_eq_single_of_mem (n%D) (mem_range.mpr (Nat.mod_lt _ hd))]
    · simp [g]
    intro a _ ha
    simp [g,Ne.symm ha]
  rw [id]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← card_range D,← sum_const,card_range]
  refine sum_le_sum fun a ha => ?_
  by_cases hp : P a
  · simpa only [g,ite_eq_left hp] using residue_bound hd (mem_range.mp ha) h
  simp only [g,ite_eq_right hp,sum_const_zero,norm_zero]
  exact (norm_nonneg _).trans (h 0)

def interval (b n : ℕ) : ℂ := if len b (n^2)+len b (n^3)=b then 1 else 0

theorem sieve_bound (hb : 2 ≤ b)
    (h : ∀ α : ℝ, ‖∑ n ∈ range (b^rootLen b), F n * interval b n * turnZ (α*n)‖ ≤ E) :
    ‖∑ n ∈ A b, F n‖ ≤ b*E := by
  have hd : 0 < b-1 := by omega
  have hmod (n : ℕ) : DigitSumOK b 2 3 (n%(b-1)) ↔ DigitSumOK b 2 3 n := by
    have m : Nat.ModEq (b-1) (n%(b-1)) n := Nat.mod_mod _ _
    have r := (m.pow 2).add (m.pow 3)
    exact ⟨fun e => r.symm.trans e, fun e => r.trans e⟩
  let N := b^rootLen b
  have eq : A b = (range N).filter
      (fun n => len b (n^2)+len b (n^3)=b ∧ DigitSumOK b 2 3 n) := by
    ext n
    rw [mem_filter,mem_range,mem_sieveRoots hb (by decide)]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    have t := Joint.root_size hb ((mem_sieveRoots hb (by decide)).mpr h)
    simpa only [N,t.2] using lt_pow_len hb n
  have t := periodic_filter (F:=fun n => F n * interval b n) hd (DigitSumOK b 2 3) h
  have ep := (norm_nonneg _).trans (h 0)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le b 1)) ep)
  apply le_trans _ t
  rw [eq,sum_filter]
  apply le_of_eq
  apply congrArg (fun x : ℂ => ‖x‖)
  apply sum_congr rfl
  intro n _
  simp only [interval,hmod]
  split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto

end
end Niceness.Audit.Weyl
