import StripSingle

/-! # Restoring the true digit product and exceptional rows -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Progression Many
open scoped Classical BigOperators

variable {b r s N R P : ℕ} [NeZero b] {I : Finset (Fin b)}
  {f : Family b} {W F : ℤ → ℂ} {τ η ξ : ℝ} {A : Finset ℕ}

def signal (s : ℕ) (I : Finset (Fin b)) (f : Family b) (W : ℤ → ℂ)
    (l : List Block) (F : ℤ → ℂ) (n : ℤ) :=
  W n * factors s I f n * F n * value l n

def rows (P R x : ℕ) (g : ℤ → ℂ) := ‖∑ z ∈ range R, g (x+P*(z:ℤ))‖

theorem factors_cap (hf : ∀ i, Contour.Bounded (f i)) (s : ℕ) (I : Finset (Fin b)) :
    unitAE (factors s I f) := by
  intro n
  rw [factors,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _)

theorem unit_mul {g k : ℤ → ℂ} (hg : unitAE g) (hk : unitAE k) :
    unitAE (fun n => g n * k n) := by
  intro n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg n)).trans (hk n)

theorem signal_unit (hf : ∀ i, Contour.Bounded (f i)) (hw : unitAE W) (hF : unitAE F)
    (s : ℕ) (I : Finset (Fin b)) (l : List Block) : unitAE (signal s I f W l F) :=
  unit_mul (unit_mul (unit_mul hw (factors_cap hf s I)) hF) (value_cap l)

theorem row_gap (hf : ∀ i, Contour.Bounded (f i)) (hw : unitAE W) (hF : unitAE F)
    (s : ℕ) (I : Finset (Fin b)) (l : List Block)
    (valid : ∀ w ∈ l, w.Valid N P R) (ps : P*R ≤ N) (ht : 1/(R:ℝ) ≤ τ)
    {x : ℕ} (hx : x < N) :
    rows P R x (signal s I f W l F) ≤ 2*Upper.cuts R τ (windows l P x) +
      line P R x s I f W l (fun z => F (x+P*z)) := by
  unfold rows line
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add _ le_rfl
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (approx l valid ps ht hx)
  apply sum_le_sum
  intro z _
  let n : ℤ := x+P*(z:ℤ)
  let a := W n * factors s I f n * F n
  let c := Upper.nuisance (windows l P x) z
  have hu : ‖a‖ ≤ 1 := (unit_mul (unit_mul hw (factors_cap hf s I)) hF) n
  change ‖a*value l n - factors s I f n * (W n * (c * F n))‖ ≤ ‖value l n - c‖
  rw [show factors s I f n * (W n * (c*F n)) = a*c by unfold a;ring,←mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem mean (hf : ∀ i, Contour.Bounded (f i)) (hw : unitAE W) (hF : unitAE F)
    (s : ℕ) (I : Finset (Fin b)) (l : List Block)
    (valid : ∀ w ∈ l, w.Valid N P R) (ps : P*R ≤ N)
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/256) (hA : A ⊆ range N)
    (bad : ((range N \ A).card:ℝ) ≤ N*ξ)
    (bound : ∑ x ∈ A, line P R x s I f W l (fun z => F (x+P*z)) ≤ N*R*(2*η)) :
    ∑ x ∈ range N, rows P R x (signal s I f W l F) ≤
      N*R*(ξ + l.length*(4096*τ) + 2*η) := by
  rw [←sum_sdiff hA]
  have hunit := signal_unit hf hw hF s I l
  have one (x) (_ : x ∈ range N \ A) : rows P R x (signal s I f W l F) ≤ R := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s:=range R) fun z _ => hunit (x+P*(z:ℤ))
  have e := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at e
  have m := sum_le_sum (s:=A) fun x hx => row_gap hf hw hF s I l valid ps ht
    (mem_range.mp (hA hx))
  rw [sum_add_distrib,←mul_sum] at m
  have c := all_cuts l valid ps ht hu
  have k := (sum_le_sum_of_subset_of_nonneg hA
    (fun x _ _ => cuts_nonneg R τ (windows l P x))).trans c
  exact (add_le_add (e.trans (mul_le_mul_of_nonneg_right bad (by positivity)))
    (m.trans (add_le_add (mul_le_mul_of_nonneg_left k (by norm_num)) bound))).trans_eq (by ring)

end Niceness.Audit.Strip
