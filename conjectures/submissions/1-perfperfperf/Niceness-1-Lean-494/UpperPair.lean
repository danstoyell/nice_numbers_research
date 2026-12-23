import UpperDerivative
import AuxDense

/-!
# Averaging two translates on the same upper slope

The displacement may depend on the outer point but has bounded mass in
each arc of diameter comparable to one digit of the target word. Apply
this bound uniformly in the fractional grid offset. In the notation of
one/high.md this gives the first term in (6).
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem diff_model (s : ℕ) (f : G → ℂ) : powerAE s f = Dual.cubePower s f := by
  induction s generalizing f with
  | zero =>
    have hu : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
    simp only [Dual.cubePower,Dual.cubeMean,hu,prod_singleton,Dual.vertex_empty,
      Fintype.expect_const,powerAE,meanAE]
    rw [Fintype.expect_eq_sum_div_card]
  | succ s ih =>
    rw [powerAE,derivative_power,Fintype.expect_eq_sum_div_card]
    simp_rw [ih]
    rfl

theorem sqrt_power (s : ℕ) (f : G → ℂ) :
    √(powerAE (s+1) f) = Dual.gowersNorm (s+1) f ^ (2^s) := by
  rw [diff_model,← Dual.gowersNorm_pow (by omega),pow_succ (2:ℕ),pow_mul]
  exact Real.sqrt_sq (pow_nonneg (norm_pos (by omega) _) _)

variable {M D K T : ℕ} [NeZero K] [NeZero M]

def ArcBound (T K : ℕ) (φ : ℕ → ℝ) : Prop :=
  ∀ y, (((range T).filter fun i => edgeAD (1/(K:ℝ)) (φ i-y)).card : ℝ) ≤ 512*T/K

def Offset (T K : ℕ) (p q φ : ℕ → ℝ) : Prop :=
  ∀ i ∈ range T, ∃ a : ℤ, (q i - p i)/K = φ i + a

theorem pair_fixed {p q φ : ℕ → ℝ} (hφ : ArcBound T K φ) (hoff : Offset T K p q φ)
    (hd : M=K*D) (f : ZMod K → ℂ) (s : ℕ) (z : ZMod M) :
    ∑ i ∈ range T, √(powerAE (s+1) (sliceAE (embedAF hd) (twinsAG f (p i) (q i)) z)) ≤
      512*T * Dual.gowersNorm (s+2) f ^ (2^(s+1)) := by
  simp only [twin_energyAG]
  let d := fun i => sepIndexAG K (z.val*(K:ℝ)/M+p i) (z.val*(K:ℝ)/M+q i)
  have hm (k : ZMod K) : ∑ _i ∈ (range T).filter (fun i => d i = k), (1:ℝ) ≤ 512*T/K := by
    refine le_trans ?_ (hφ (k.val/(K:ℝ)))
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hmem,rfl⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨hmem,sep_arcAG ?_⟩
    rw [add_sub_add_left_eq_sub]
    exact hoff i hmem
  have hw := weighted_pairAG (W := T) (fun _ => 1) d s f _ hm (by positivity)
  rw [sqrt_power (s+1)] at hw
  simpa only [one_mul,d] using hw

theorem pair_sum {p q φ : ℕ → ℝ} (hφ : ArcBound T K φ) (hoff : Offset T K p q φ)
    (hd : M=K*D) (f : ZMod K → ℂ) (s : ℕ) :
    ∑ i ∈ range T, mainAH hd f s (p i) (q i) ≤
      512*T * Dual.gowersNorm (s+2) f ^ (2^(s+1)) := by
  unfold mainAH
  rw [sum_comm]
  simp only [← mul_sum]
  rw [mul_sum]
  apply le_trans (sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (pair_fixed hφ hoff hd f s z)
      (show 0 ≤ 1/(Fintype.card (ZMod M):ℝ) by positivity))
  rw [sum_const, card_univ,nsmul_eq_mul,← mul_assoc,mul_one_div_cancel (by positivity),one_mul]

end Niceness.Audit.Upper
