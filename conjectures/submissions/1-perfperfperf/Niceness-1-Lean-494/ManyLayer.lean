import GroupRows
import Dual

/-! # Writing a dual function as one row per direction
A row may see all later variables. Its own variable occurs through a
single translate by the input. Padding at the outside of this recursion
gives a common number of rows for heterogeneous orders.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Niceness.Audit.Dual Row
open scoped ComplexConjugate BigOperators

variable {G : Type} [AddCommGroup G]

def Layer : (r : ℕ) → (Aux G r → G → ℂ) → Prop
  | 0, Y => ∀ a x, Y a x = 1
  | r+1, Y => ∃ (Z f : Aux G r → G → ℂ), Layer r Z ∧ (∀ a x, ‖f a x‖ ≤ 1) ∧
      ∀ (a : Aux G r) (y x : G), Y (a,y) x = f a (y+x) * Z a x

theorem layer_conj {r : ℕ} {Y : Aux G r → G → ℂ} (h : Layer r Y) :
    Layer r (fun a x => conj (Y a x)) := by
  induction r with
  | zero => rw [Layer] at h ⊢; simp [h]
  | succ r ih =>
    rw [Layer] at h ⊢
    obtain ⟨Z,f,hZ,hf,he⟩ := h
    exact ⟨_,fun a x => conj (f a x),ih hZ,by simpa,fun a y x => by rw [he,map_mul]⟩

def dirs (G : Type) : (r : ℕ) → Aux G r ≃ (Fin r → G)
  | 0 => Equiv.ofUnique Unit _
  | r+1 => ((dirs G r).prodCongr (Equiv.refl G)).trans
      ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => G))

def hollow {r : ℕ} (f : G → ℂ) (x : G) (h : Fin r → G) :=
  ∏ ω ∈ (univ : Finset (Finset (Fin r))).erase ∅, vertex f x h ω

private theorem succ_powerset (j : ℕ) :
    ((univ : Finset (Fin j)).map (Fin.succEmb j)).powerset =
      (univ : Finset (Finset (Fin j))).map (mapEmbedding (Fin.succEmb j)).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro ω hω
    obtain ⟨s, _, rfl⟩ := mem_map.mp hω
    apply mem_powerset.mpr
    exact map_subset_map.mpr (subset_univ s)
  · simp only [card_map, card_powerset, card_univ, Fintype.card_finset, le_refl]

theorem hollow_cons {r : ℕ} (f : G → ℂ) (x s : G) (h : Fin r → G) :
    hollow f x (Fin.cons s h : Fin (r+1) → G) =
      conj (∏ ω : Finset (Fin r), vertex f (s+x) h ω) * hollow f x h := by
  have hzero (S : Finset (Fin r)) : 0 ∉ S.map (Fin.succEmb r) := by simp [Fin.succEmb]
  have hu : (univ : Finset (Finset (Fin (r+1)))) =
      (insert 0 ((univ : Finset (Fin r)).map (Fin.succEmb r))).powerset := by
    rw [←powerset_univ, Fin.univ_succ r, cons_eq_insert]
    rfl
  have replace {n : ℕ} (u : Fin n → G) :
      hollow f x u = ∏ ω : Finset (Fin n), if ω = ∅ then (1 : ℂ) else vertex f x u ω := by
    rw [←mul_prod_erase _ _ (mem_univ ∅), ite_eq_left rfl,one_mul]
    apply prod_congr rfl
    intro ω hω
    rw [ite_eq_right (mem_erase.mp hω).1]
  rw [replace,replace,hu,prod_powerset_insert (hzero _),succ_powerset,prod_map,prod_map,
    mul_comm (conj _),map_prod]
  congr 1
  · apply prod_congr rfl
    intro ω _
    simp [vertex, sum_map, Fin.succEmb]
  · apply prod_congr rfl
    intro ω _
    change (if insert 0 (ω.map (Fin.succEmb r)) = ∅ then (1 : ℂ) else
      vertex f x (Fin.cons s h) (insert 0 (ω.map (Fin.succEmb r)))) = _
    rw [ite_eq_right (insert_ne_empty _ _),vertex,card_insert_of_notMem (hzero _),card_map,
      sum_insert (hzero _),sum_map]
    by_cases hω : Even ω.card <;>
      simp [vertex,hω,Nat.even_add_one,Fin.succEmb,add_left_comm,add_comm]

theorem hollow_layer {f : G → ℂ} (hf : Energy.Bounded f) (r : ℕ) :
    Layer r (fun a x => hollow f x (dirs G r a)) := by
  induction r with
  | zero =>
    rw [Layer]
    intro a x
    have hm : (univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by decide
    rw [hollow,hm,prod_empty]
  | succ r ih =>
    rw [Layer]
    refine ⟨_, fun a x => conj (∏ ω : Finset (Fin r), vertex f x (dirs G r a) ω),ih,?_,?_⟩
    · intro a x
      rw [Complex.norm_conj,norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => vertex_bound hf _ _ _)
    · exact fun a y x => hollow_cons f x y (dirs G r a)

variable [Fintype G]

def HasLayer (r : ℕ) (f : G → ℂ) : Prop :=
  ∃ Y : Aux G r → G → ℂ, Layer r Y ∧ ∀ x, f x = 𝔼 a, Y a x

theorem layer_pad {r t : ℕ} {f : G → ℂ} (hf : HasLayer r f) (hrt : r ≤ t) :
    HasLayer t f := by
  induction t, hrt using Nat.le_induction with
  | base => exact hf
  | succ t _ ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    let Z : Aux G (t+1) → G → ℂ := fun a x => Y (show Aux G t × G from a).1 x
    refine ⟨Z,?_,?_⟩
    · rw [Layer]
      exact ⟨Y, fun _ _ => 1,hY, fun _ _ => norm_one.le, fun _ _ _ => (one_mul _).symm⟩
    intro x
    change f x = 𝔼 a : Aux G t × G, Y a.1 x
    rw [←univ_product_univ,expect_product]
    simp only [Fintype.expect_const,hy]

theorem atom_layer {r : ℕ} {f : G → ℂ} (hf : f ∈ atoms G r) :
    HasLayer r f := by
  obtain ⟨j,_,hj,g,hg,rfl⟩ := hf
  apply layer_pad _ hj
  refine ⟨_,layer_conj (hollow_layer hg j),?_⟩
  intro x
  change conj (𝔼 h : Fin j → G, hollow g x h) = _
  rw [←Fintype.expect_equiv (dirs G j) (fun a => hollow g x (dirs G j a))
    (fun h => hollow g x h) (fun _ => rfl)]
  simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

end Niceness.Audit.Many
