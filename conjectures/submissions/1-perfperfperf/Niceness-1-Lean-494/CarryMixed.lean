import CarryFar

/-!
# Mixed Gowers cubes and two faces in an arbitrary direction

The change of variables is adapted from Niceness C3 Spectrum.lean and
Carries.lean, copyright (c) 2026 Dan Stoyell, MIT license as reproduced
in LICENSE-upstream.txt.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

def mixed (f : Face s → G → ℂ) :=
  𝔼 x, 𝔼 h : Fin s → G, ∏ A : Face s, Dual.vertex (f A) x h A

def reflect (i : Fin s) (f : Face s → G → ℂ) (A : Face s) := f (insert i A)

def slice (i : Fin s) (f : Face s → G → ℂ) (u : Fin s → G) :=
  𝔼 x, ∏ A : Face s, if i ∈ A then 1 else Dual.vertex (f A) x u A

def axes (i : Fin s) (G : Type) [AddCommGroup G] :
    ((Fin s → G) × G × G) ≃ ((G × (Fin s → G)) × G) where
  toFun z := ((z.2.1,Function.update z.1 i (z.2.2-z.2.1)),z.1 i)
  invFun w := (Function.update w.1.2 i w.2,w.1.1,w.1.2 i+w.1.1)
  left_inv := by rintro ⟨u,x,y⟩;simp
  right_inv := by rintro ⟨⟨x,u⟩,y⟩;simp

omit [Fintype G] in
theorem paired (i : Fin s) (f : Face s → G → ℂ) (u : Fin s → G) (x y : G) :
    (∏ A : Face s, Dual.vertex (f A) x (Function.update u i (y-x)) A) =
    (∏ A : Face s, if i ∈ A then 1 else Dual.vertex (f A) x u A) *
      conj (∏ A : Face s, if i ∈ A then 1 else Dual.vertex (reflect i f A) y u A) := by
  let z := Function.update u i (y-x)
  have hz (A : Face s) (ha : i ∉ A) : ∑ j ∈ A, z j = ∑ j ∈ A, u j :=
    sum_congr rfl fun j hj => Function.update_of_ne (by rintro rfl;contradiction) _ _
  rw [split_axis i, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro A _
  by_cases hi : i ∈ A
  · simp [hi]
  rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right hi]
  have hy : x + ∑ j ∈ insert i A, z j = y + ∑ j ∈ A, u j := by
    rw [sum_insert hi,hz A hi,show z i = y-x by simp [z],← add_assoc,add_sub_cancel]
  unfold Dual.vertex
  simp only [show Function.update u i (y-x) = z from rfl, hy, hz _ hi, reflect,
    card_insert_of_notMem hi,Nat.even_add_one]
  by_cases h : Even A.card <;> simp [h]

theorem pairing (i : Fin s) (f : Face s → G → ℂ) :
    mixed f = 𝔼 u, slice i f u * conj (slice i (reflect i f) u) := by
  let H := fun w : (G × (Fin s → G)) × G =>
    ∏ A : Face s, Dual.vertex (f A) w.1.1 w.1.2 A
  have he : 𝔼 w, H w = mixed f := by
    rw [← univ_product_univ, expect_product, ← univ_product_univ, expect_product]
    simp only [H,Fintype.expect_const,mixed]
  rw [← he, ← Fintype.expect_equiv (axes i G) (fun z => H (axes i G z)) _ (fun _ => rfl),
    ← univ_product_univ, expect_product]
  apply expect_congr rfl
  intro u _
  rw [← univ_product_univ, expect_product,slice,slice,conj_mean,expect_mul]
  apply expect_congr rfl
  intro x _
  rw [mul_expect]
  exact expect_congr rfl fun y _ => paired i f u x y

theorem reflect_le (i : Fin s) (f : Face s → G → ℂ) (hf : ∀ A, Contour.Bounded (f A)) :
    ‖mixed f‖^2 ≤ ‖mixed (reflect i f)‖ := by
  have hb (u : Fin s → G) : ‖slice i f u‖ ≤ 1 := by
    apply (Circle.norm_average _).trans
    apply expect_le univ_nonempty
    intro x _
    rw [norm_prod]
    apply prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro A _
    split
    · exact norm_one.le
    · exact Dual.vertex_bound (hf A) x u A
  have hl : ‖mixed f‖ ≤ 𝔼 u, ‖slice i (reflect i f) u‖ := by
    rw [pairing i]
    apply (Circle.norm_average _).trans
    apply expect_le_expect
    intro u _
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb u)
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ((Circle.mean_sq _).trans ?_)
  refine le_trans ?_ (Complex.re_le_norm _)
  have hr : reflect i (reflect i f) = reflect i f := by funext A; simp [reflect]
  rw [pairing i,hr,Complex.re_expect]
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,le_refl]

end Niceness.Audit.Carry
