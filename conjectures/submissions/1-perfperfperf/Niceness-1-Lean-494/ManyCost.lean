import ManyLayer

/-! # A uniform coefficient bound for the structured term
The number of entries is immaterial because all layers of a given height
are treated together. We only track the sum of absolute coefficients.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row Energy
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {B C : ℝ} {f g : G → ℂ}

def Simple (r : ℕ) (f : G → ℂ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (Y : X → Aux G r → G → ℂ),
    (∀ i, Layer r (Y i)) ∧ ∀ x, f x = ∏ i, 𝔼 a, Y i a x

theorem simple_one : Simple r (1 : G → ℂ) :=
  ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,by simp⟩

theorem simple_atom (hf : f ∈ Dual.atoms G r) : Simple r f := by
  obtain ⟨Y,hY,he⟩ := atom_layer hf
  exact ⟨Unit,inferInstance,fun _ => Y,fun _ => hY,by simpa using he⟩

theorem Simple.mul (hf : Simple r f) (hg : Simple r g) : Simple r (f*g) := by
  obtain ⟨X,_,Y,hY,he⟩ := hf
  obtain ⟨U,_,Z,hZ,hg⟩ := hg
  refine ⟨X ⊕ U,inferInstance,Sum.elim Y Z,?_,?_⟩
  · rintro (x|u)
    · exact hY x
    · exact hZ u
  · intro x
    rw [Pi.mul_apply,he,hg,Fintype.prod_sum_type]
    rfl

theorem Simple.conjugate (hf : Simple r f) : Simple r (star f) := by
  obtain ⟨X,_,Y,hY,he⟩ := hf
  refine ⟨X,inferInstance,fun i a x => conj (Y i a x),fun i => layer_conj (hY i),?_⟩
  intro x
  simp only [Pi.star_apply,Complex.star_def,he,map_prod,Fintype.expect_eq_sum_div_card,
    map_div₀,map_sum,map_natCast]

def Cost (r : ℕ) (B : ℝ) (f : G → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (m : J → G → ℂ),
    (∑ j, ‖c j‖) ≤ B ∧ (∀ j, Simple r (m j)) ∧ ∀ x, f x = ∑ j, c j * m j x

theorem Cost.mono (h : Cost r B f) (hBC : B ≤ C) : Cost r C f := by
  obtain ⟨J,ht,c,m,hc,hm,he⟩ := h
  exact ⟨J,ht,c,m,hc.trans hBC,hm,he⟩

theorem Cost.nonneg (h : Cost r B f) : 0 ≤ B := by
  obtain ⟨_,_,_,_,hc,_⟩ := h
  exact (sum_nonneg (fun _ _ => norm_nonneg _)).trans hc

theorem Simple.cost (hf : Simple r f) : Cost r 1 f :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => f,by simp,fun _ => hf,by simp⟩

theorem Cost.add (hf : Cost r B f) (hg : Cost r C g) : Cost r (B+C) (f+g) := by
  obtain ⟨I,_,c,m,hc,hm,he⟩ := hf
  obtain ⟨J,_,d,n,hd,hn,hg⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim c d,Sum.elim m n,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc hd
  · rintro (i|j)
    · exact hm i
    · exact hn j
  · intro x
    rw [Pi.add_apply,he,hg,Fintype.sum_sum_type]
    rfl

theorem Cost.mul (hf : Cost r B f) (hg : Cost r C g) : Cost r (B*C) (f*g) := by
  have hB := hf.nonneg
  obtain ⟨I,_,c,m,hc,hm,he⟩ := hf
  obtain ⟨J,_,d,n,hd,hn,hg⟩ := hg
  refine ⟨I × J,inferInstance,fun p => c p.1 * d p.2,
    fun p => m p.1 * n p.2,?_,fun p => (hm p.1).mul (hn p.2),?_⟩
  · apply le_trans _ (mul_le_mul hc hd (sum_nonneg fun _ _ => norm_nonneg _) hB)
    simp only [Fintype.sum_prod_type,sum_mul_sum,norm_mul,le_refl]
  · intro x
    rw [Pi.mul_apply,he,hg,sum_mul_sum,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring
end Niceness.Audit.Many
