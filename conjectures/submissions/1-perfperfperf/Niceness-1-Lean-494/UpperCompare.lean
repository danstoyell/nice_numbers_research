import UpperFit

/-! # Weighted comparison is stable under products and conjugation -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

structure Near (W : ℕ) (w : ℕ → ℝ) (τ : ℝ) (n : ℕ) (f g : ℕ → ℂ) : Prop where
  left : ∀ i, ‖f i‖ ≤ 1
  right : ∀ i, ‖g i‖ ≤ 1
  cost : ∑ i ∈ range W, w i * ‖f i-g i‖ ≤ n * (3072*τ*W)

variable {W n m : ℕ} {w : ℕ → ℝ} {τ : ℝ} {f g u v : ℕ → ℂ}

theorem Near.conjugate (h : Near W w τ n f g) :
    Near W w τ n (fun i => conj (f i)) (fun i => conj (g i)) := by
  refine ⟨fun i => by simpa using h.left i, fun i => by simpa using h.right i,?_⟩
  simpa only [← map_sub, RCLike.norm_conj] using h.cost

theorem Near.mul (hw : ∀ i, 0 ≤ w i) (a : Near W w τ n f g) (b : Near W w τ m u v) :
    Near W w τ (n+m) (fun i => f i * u i) (fun i => g i * v i) := by
  have hp {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  refine ⟨fun i => hp (a.left i) (b.left i),fun i => hp (a.right i) (b.right i),?_⟩
  rw [Nat.cast_add,add_mul]
  apply le_trans _ (add_le_add a.cost b.cost)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g i * u i) _).trans
  rw [←sub_mul,←mul_sub,norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (b.left i))
    (mul_le_of_le_one_left (norm_nonneg _) (a.right i))

theorem Near.prod {ι : Type} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℕ → ℂ}
    (h : ∀ u, Near W w τ 1 (a u) (b u)) (I : Finset ι) :
    Near W w τ I.card (fun i => ∏ u ∈ I, a u i) (fun i => ∏ u ∈ I, b u i) := by
  induction I using Finset.induction_on with
  | empty => constructor <;> simp
  | @insert u I hu ih =>
    simp only [prod_insert hu,card_insert_of_notMem hu,Nat.add_comm I.card]
    exact Near.mul hw (h u) ih

variable {R P c p S Q K i j z : ℕ}

theorem Fit.estimate (h : Fit R P W c p S τ)
    {x : ℕ → ℝ} (hx : Rim R P W c p x)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (he : ∀ i < W, ¬ edgeAD τ (x i) → f i = g i) :
    Near W (weight R P c p) τ 1 f g := by
  refine ⟨hf,hg,?_⟩
  have hb := h.toCell.arc hx h.tl h.upper (F := fun i => edgeAD τ (x i)) (by
    intro i _ ha
    obtain ⟨k,hk⟩ := ha
    exact ⟨k,by linarith [abs_nonneg (x i-k)]⟩)
  rw [sum_filter] at hb
  apply le_trans _ ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by simp;ring))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  split
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (hf i) (hg i)).trans (by norm_num))) (weight_pos _ _ _ _ _)
  · rename_i hn
    rw [he i (mem_range.mp hi) hn, sub_self,norm_zero,mul_zero,mul_zero]

theorem Fit.band (h : Fit R P W c p S τ) {b : Band} (hb : b.Valid R P Q K S)
    (hi : i ∈ range (R^20)) (hj : j ∈ range (R^20)) (hz : z ∈ range R) :
    Near W (weight R P c p) τ 1 (fun y => b.factor P (loc p y) (step R c) i j z)
      (fun y => (b.win P (loc p y) (step R c) i j).val z) := by
  apply h.estimate (h.rim hb i j z) (fun _ => b.bound _) (fun _ => b.bound _)
  intro y hy hn
  symm
  refine congrArg b.val (stableAD (p:=0) ?_ hn)
  simpa only [Int.cast_zero,Int.cast_natCast,mul_zero,sub_zero] using h.close hb hi hj hz hy

end Niceness.Audit.Upper
