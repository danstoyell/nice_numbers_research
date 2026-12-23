import ManyStripScale
import PairedLayoutF

noncomputable section
namespace Niceness.Audit.StripLayout
open Finset AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
variable {b s L u p : ℕ} [NeZero b] {f : Family b}

theorem actual_square (hf : ∀ i, Contour.Bounded (f i)) (n : ℕ) (i : Fin b) (h : i.val < s) :
    f i (readDigit b (argument b s 0 1 i) n) =
      (Core.weights 0 f hf).f i.val (AuxNiceness.dig b (n^2) i.val) := by
  rw [argument,input_read]
  simp only [Core.weights,Core.extend,place,exponent,ite_eq_left h,one_mul,zero_add,
    dite_eq_left i.isLt,Fin.eta,← Nat.cast_pow,← Int.natCast_ediv,Int.cast_natCast]
  apply congrArg (f i)
  apply Fin.ext
  simp only [PairedLayout.digit_value,AuxNiceness.dig,Nat.mod_mod]

theorem square_eq (hf : ∀ i, Contour.Bounded (f i)) (n : ℕ) (hs : low L u p 2 ≤ s) (sb : s ≤ b) :
    factors s ((region b s L u p).filter fun i => i.val < s) f n =
      rawAI b (2*p) (low L u p 2-2*p) 2 n (Core.weights 0 f hf) := by
  unfold factors rawAI
  apply prod_bij (fun i _ => i.val-2*p)
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have e := region_mem hi
    simp only [place,exponent,ite_eq_left h] at e
    exact mem_range.mpr (by omega)
  · intro i hi j hj eq
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨hj,k⟩ := mem_filter.mp hj
    have a := region_mem hi
    have c := region_mem hj
    simp only [place,ite_eq_left h,ite_eq_left k] at a c
    exact Fin.ext (by omega)
  · intro k hk
    rw [mem_range] at hk
    let i : Fin b := ⟨2*p+k,by omega⟩
    have h : i.val < s := by dsimp [i];omega
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩,?_⟩
    · simp only [place,exponent,ite_eq_left h]; dsimp [i]; omega
    dsimp [i];omega
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  have e := region_mem hi
  simp only [place,ite_eq_left h] at e
  rw [actual_square hf n i h,Nat.add_sub_of_le e.1]

theorem cube_eq (hf : ∀ i, Contour.Bounded (f i)) (n : ℕ) (hs : s+low L u p 3 ≤ b) :
    factors s ((region b s L u p).filter fun i => ¬ i.val < s) f n =
      rawAI b (2*p) (low L u p 3-2*p) 3 n (Core.weights s f hf) := by
  unfold factors rawAI
  apply prod_bij (fun i _ => i.val-s-2*p)
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have e := region_mem hi
    simp only [place,exponent,ite_eq_right h] at e
    exact mem_range.mpr (by omega)
  · intro i hi j hj eq
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨hj,k⟩ := mem_filter.mp hj
    have a := region_mem hi
    have c := region_mem hj
    simp only [place,ite_eq_right h,ite_eq_right k] at a c
    exact Fin.ext (by omega)
  · intro k hk
    rw [mem_range] at hk
    let i : Fin b := ⟨s+2*p+k,by omega⟩
    have h : ¬ i.val < s := by dsimp [i];omega
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩,?_⟩
    · simp only [place,exponent,ite_eq_right h]; dsimp [i]; omega
    dsimp [i];omega
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  have e := region_mem hi
  simp only [place,ite_eq_right h] at e
  rw [PairedLayout.actual_digit hf n i (s:=s) (by omega),Nat.add_sub_of_le e.1]

end Niceness.Audit.StripLayout
