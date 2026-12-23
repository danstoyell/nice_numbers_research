import ParticleAggregate
import ProgressionEdges

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {P R D d U : ℕ}

theorem cubic (large : 32 ≤ R) (width : R^200 ≤ P) (low : P^2 ≤ D)
    (high : D ≤ (P*R^2)^2) (dp : 0<d) (du : d ≤ R) (a : ℝ) :
    ‖∑ i ∈ range (P*R), turnZ (d*(((i:ℝ)+a)^3/D))‖ ≤ ((P*R:ℕ):ℝ)/R := by
  have rp : 0<R := by omega
  have pp := (pow_pos rp 200).trans_le width
  have base : Place R P P 2 :=
    ⟨large,width,pp,Nat.le_mul_of_pos_right _ (by positivity),
      Or.inl ⟨rfl,Nat.le_mul_of_pos_right _ (by positivity)⟩⟩
  have dl : P ≤ D := (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) _).trans low
  have mp := pp.trans_le dl
  have hl : 12 ≤ R^4 :=
    (show 12≤R by omega).trans (Nat.le_self_pow (by decide) _)
  have hr : P*R ≤ P*R^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have lo : 1 ≤ d/(D:ℝ)*((P*R^2:ℕ):ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast high.trans (Nat.le_mul_of_pos_left _ dp)
  have bound : 24*(d/(D:ℝ))*((R^4:ℕ):ℝ)^14 ≤ 1 := by
    apply le_trans _ (base.bound du)
    gcongr
  have t := cubicAC hl base.size hr lo bound (3*a*d/D) (3*a^2*d/D) (a^3*d/D)
  apply le_trans _ (t.trans base.budget)
  apply le_of_eq
  apply congrArg norm
  apply sum_congr rfl
  intro i _
  apply congrArg turnZ
  ring

theorem one_edge (large : 32 ≤ R) (width : R^200 ≤ P) (low : P^2 ≤ D)
    (high : D ≤ (P*R^2)^2) (ub : 128 ≤ U) (ur : U ≤ R) (a : ℝ) :
    ∑ x ∈ range P, ∑ z ∈ range R, boundary U (((x:ℝ)+a+P*z)^3/D) ≤
        (P:ℝ)*(1024*(1/(U:ℝ))*R) := by
  let f := fun i : ℕ => ((i:ℝ)+a)^3/D
  have rp : 0<R := by omega
  have up : 0<U := by omega
  have e := edge (K:=P*R) (f:=f) rp
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr ur))
    (one_div_le_one_div_of_le (by norm_num) (show (128:ℝ) ≤ U by exact_mod_cast ub))
    (fun _ hd hu => cubic large width low high hd hu a)
  apply le_trans _ (e.trans_eq (by push_cast;ring))
  have ec : ((edgeSet (P*R) (1/U) f).card:ℝ) =
      ∑ i ∈ range (P*R), boundary U (f i) := by
    unfold boundary
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [ec,place_sum P R,sum_comm]
  exact le_of_eq (sum_congr rfl fun z _ => sum_congr rfl fun x _ =>
    congrArg (boundary U) (by unfold f;push_cast;ring))

end Niceness.Audit.Particle
