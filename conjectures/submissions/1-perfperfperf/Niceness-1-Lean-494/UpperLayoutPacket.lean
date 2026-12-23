import UpperLayoutChoice

/-! The selected cubic factor as the exact carry packet. -/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open AuxNiceness.C3.Cost.Carry (wordW)
open scoped Classical
variable {b L g t j s a d : ℕ} [NeZero b]

def target (h : WeightsAI b) (L g t j : ℕ) :=
  wordW b (digits L g t j) (sliceAI h (start L g t j))

theorem word_cap (f : WeightsAI b) (a d : ℕ) :
    boundedAE (wordW b d (sliceAI f a)) := by
  intro x
  rw [wordW,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => f.cap _ _ (Nat.mod_lt _ (NeZero.pos b)))

theorem target_cap (h : WeightsAI b) (L g t j : ℕ) : boundedAE (target h L g t j) :=
  word_cap h _ _

theorem packet_norm (h : WeightsAI b) (s a d : ℕ) :
    Dual.gowersNorm s (wordW b d (sliceAI h a)) =
      Dual.gowersNorm s (Carry.packet d (Core.restrict (b:=b) (sliceAI h a))) := by
  unfold Dual.gowersNorm
  exact congrArg (fun q : ℝ => q ^ (((2^s:ℕ):ℝ)⁻¹))
    (Core.change_model (s:=s) (b^d) (fun x => ∏ i ∈ range d, h.f (a+i) (x / b^i % b)))

variable {F : Circle.Masks b} {C : Finset (Fin b)} {lam D : ℝ}

theorem packet_target (l : Scale (rootLen b) g t)
    (hf : ∀ i, Contour.Bounded (F i)) (hC : ∀ i ∈ C, Many.upper radius b s i)
    (hsize : C.card ≤ count *
      (insideAI (localSet s (rootLen b) g C) (cubeDigits (rootLen b) g) t j).card)
    (den : lam*b ≤ C.card)
    (hp : Many.PacketSmall order (lam/count) D C F) {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ order) :
    Dual.gowersNorm n (target (Core.weights s F hf) (rootLen b) g t j) ≤ Real.exp (-D*b) := by
  let I := insideAI (localSet s (rootLen b) g C) (cubeDigits (rootLen b) g) t j
  have card : lam/count*b ≤ I.card := by
    have h : lam*b ≤ (count:ℝ)*I.card := den.trans (by exact_mod_cast hsize)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num [count]),mul_comm (I.card:ℝ)]
    exact h
  rw [target,packet_norm]
  refine hp n hn hu _ _ ?_ I (filter_subset _ _) card ?_
  · intro u x
    exact (Core.weights s F hf).cap _ _ x.isLt
  intro u hu
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_filter.mp hu).2
  have a := (l.close i (hC i hi)).1
  unfold localIndex at e
  have eq : s+(start (rootLen b) g t j+u) = i.val := by unfold start; omega
  have lt : s+(start (rootLen b) g t j+u) < b := eq.trans_lt i.isLt
  refine ⟨i,hi,?_⟩
  change Core.restrict (Core.weights s F hf).f (start (rootLen b) g t j+u) = _
  rw [Core.restrict_weights hf lt]
  exact congrArg F (Fin.ext eq)

end Niceness.Audit.UpperLayout
