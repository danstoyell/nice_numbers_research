import ManyLocalized
import ProgressionLocal

/-! # Scalar factors and structured costs on the four preliminary copies -/
noncomputable section
namespace Niceness.Audit.Many
open Finset AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate

def factors {b : ℕ} [NeZero b] (s : ℕ) (I : Finset (Fin b)) (f : Family b) (n : ℤ) :=
  ∏ i ∈ I, f i (readDigit b (argument b s 0 1 i) n)

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ} {C : ℝ}

theorem Cost.conj {g : G → ℂ} (h : Cost r C g) : Cost r C (star g) := by
  obtain ⟨I,hi,c,m,hc,hm,he⟩ := h
  refine ⟨I,hi,fun i => star (c i),fun i => star (m i),?_,fun i => (hm i).conjugate,?_⟩
  · simpa only [norm_star] using hc
  intro x
  simp only [Pi.star_apply,Complex.star_def,he,map_sum,map_mul]

theorem Vanishes.neg {k : ℕ} {p : ℤ → ℝ} (h : Vanishes k p) : Vanishes k (-p) := by
  induction k generalizing p with
  | zero =>
    rw [Vanishes] at *
    simp [h]
  | succ k ih =>
    rw [Vanishes] at h ⊢
    intro u v
    convert ih (h u v) using 1
    funext z
    simp only [diff,Pi.neg_apply]
    ring

theorem Scalar.conj {W : ℤ → ℂ} (h : Scalar C W) :
    Scalar C (fun z => (starRingEnd ℂ) (W z)) := by
  obtain ⟨I,hi,c,p,hc,hp,he⟩ := h
  refine ⟨I,hi,fun i => star (c i),fun i => -(p i),?_,fun i => (hp i).neg,?_⟩
  · simpa only [norm_star] using hc
  intro z
  simp only [he,map_sum,map_mul,Joint.Perm.wave_star,Complex.star_def,Pi.neg_apply]

abbrev Vertex := Bool × Bool

def move (h v : ℤ) (i : Vertex) := (if i.2 then v else 0) + (if i.1 then h else 0)

def signed (i : Vertex) (z : ℂ) := if i.1 = i.2 then z else conj z

theorem four_expand (W : ℤ → ℂ) (x P h v z : ℤ) :
    fourAB W (x+P*z) h v = ∏ i : Vertex, signed i (W ((x+move h v i)+P*z)) := by
  simp only [fourAB,Fintype.prod_prod_type,Fintype.prod_bool]
  simp [signed,move,add_comm,add_assoc]
  ring

theorem four_nonzero {W : ℤ → ℂ} {x P h v z : ℤ} (hw : fourAB W (x+P*z) h v ≠ 0)
    (i : Vertex) : W ((x+move h v i)+P*z) ≠ 0 := by
  intro he
  rw [four_expand] at hw
  exact hw (prod_eq_zero (mem_univ i) (by simp [signed,he]))

theorem signed_cost {g : G → ℂ} (h : Cost r C g) (i : Vertex) :
    Cost r C (fun d => signed i (g d)) := by
  by_cases e : i.1 = i.2
  · simpa only [signed,ite_eq_left e] using h
  · simpa only [signed,ite_eq_right e,Pi.star_def,Complex.star_def] using h.conj

variable {b s : ℕ} {T : Finset (Fin b)} {W : ℤ → ℂ}

theorem Localized.four (hw : Localized r s T W) (x P h v : ℤ) :
    Scalar 1 (fun z => fourAB W (x+P*z) h v) := by
  simp only [four_expand]
  apply scalar_product (A := fun i z => signed i (W ((x+move h v i)+P*z)))
  intro i
  by_cases e : i.1 = i.2
  · simpa only [signed,ite_eq_left e] using hw.2.1 (x+move h v i) P
  · simpa only [signed,ite_eq_right e] using (hw.2.1 (x+move h v i) P).conj

theorem Localized.four_bound (hw : Localized r s T W) (x h v : ℤ) :
    ‖fourAB W x h v‖ ≤ 1 := by
  simp only [fourAB,norm_mul,Complex.norm_conj]
  have h (x y : ℤ) : ‖W x‖ * ‖W y‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) (hw.1 x)).trans (hw.1 y)
  exact (mul_le_of_le_one_left (by positivity) (h _ _)).trans (h _ _)

end Niceness.Audit.Many
