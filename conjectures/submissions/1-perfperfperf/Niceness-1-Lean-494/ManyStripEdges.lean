import StripPower
import ParticleCopies

/-! # Exact inputs and integrated boundary control for sparse digits on a strip -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {I : Type} [Fintype I] {R U N : ℕ} {h D : I → ℕ} {S : Finset ℕ}

theorem strip_edge {j d : ℕ} (hd : Strip.Place R N d j) (ub : 128 ≤ U) (ur : U ≤ R)
    (a : ℝ) :
    ∑ x ∈ range N, boundary U (((x:ℝ)+a)^j/d) ≤ 1024*(1/(U:ℝ))*N := by
  have up : 0<U := by omega
  apply le_trans _ (hd.edge
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr ur))
    (one_div_le_one_div_of_le (by norm_num) (show (128:ℝ) ≤ U by exact_mod_cast ub)) a)
  unfold boundary
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem strip_edges (hd : ∀ i, Strip.Place R N (D i) (h i)) (ub : 128 ≤ U)
    (ur : U ≤ R) (hs : S ⊆ range N) (P : ℕ) :
    Edges U R N S (fun x i z => ((x:ℝ)+P*z)^(h i) / D i) := by
  intro i
  rw [sum_comm]
  apply le_trans (b:=∑ _z ∈ range R, 1024*(1/(U:ℝ))*N)
  · apply sum_le_sum
    intro z _
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by
      unfold boundary;split <;> norm_num)).trans (strip_edge (hd i) ub ur _)
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)

theorem strip_factors {b : ℕ} [NeZero b] (s P : ℕ) (A : Finset (Fin b))
    (f : Family b) (x : ℕ) (z : ℤ) :
    factors s A f ((x:ℤ)+P*z) = rawGroup b (fun i : A => liftMask (f i))
      (fun i z => ((x:ℝ)+P*z)^(exponent s i.val) / ((b^(place s i.val):ℕ):ℝ)) z := by
  unfold factors rawGroup
  rw [← prod_attach]
  apply prod_congr rfl
  intro i _
  rw [get_eq,readDigit,argument,input_eval,one_mul,zero_add]
  push_cast
  rfl

end Niceness.Audit.Many
