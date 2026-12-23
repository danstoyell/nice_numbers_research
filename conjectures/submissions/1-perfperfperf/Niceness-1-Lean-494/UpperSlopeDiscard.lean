import UpperSlopeSelect

/-! Bounds for both arithmetic exclusions on the shifts. -/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {R W P : ℕ} {m : ℕ → ℕ}

theorem Selection.discard_bound (h : Selection R W P m) (rl : 1000≤R)
    (wp : 0<W) (base : P=W*R^210) :
    ((discarded R m).card:ℝ) ≤ 512*((R^210:ℕ):ℝ)/(R:ℝ) := by
  have rp : 0 < R := by omega
  let I := Icc 1 (R^99)
  let E := fun k : ℕ => (range (R^210)).filter fun a : ℕ =>
    NearInteger (((6*(R*k):ℕ):ℝ)*a/((R^210:ℕ):ℝ)) (1/((R^100:ℕ):ℝ))
  have sub : discarded R m ⊆ I.biUnion E := by
    intro a ha
    obtain ⟨ht,k,hk⟩ := mem_filter.mp ha
    have kp : 0 < k := Nat.pos_of_mul_pos_left (by rw [← hk];exact h.pos _ : 0 < R*k)
    have ku := Nat.le_of_mul_le_mul_left (show R*k ≤ R*R^99 by
      rw [← hk,← pow_succ'];exact h.cap _) rp
    refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨kp,ku⟩,mem_filter.mpr ⟨ht,?_⟩⟩
    obtain ⟨z,hz⟩ := h.approx a
    refine ⟨z,?_⟩
    rw [base,hk] at hz
    push_cast at hz ⊢
    rw [show 6*((R:ℝ)*k)*((W:ℝ)*a)/((W:ℝ)*R^210) =
      6*((R:ℝ)*k)*a/R^210 by field_simp] at hz
    exact hz
  have e (k : ℕ) (hk : k ∈ I) : ((E k).card:ℝ) ≤ 512*((R^210:ℕ):ℝ)/((R^100:ℕ):ℝ) := by
    obtain ⟨kp,ku⟩ := mem_Icc.mp hk
    have kp' : 0 < k := kp
    apply residues (by positivity) _ (by positivity)
    calc
      6*(R*k)*R^100 ≤ 6*(R*R^99)*R^100 := by gcongr
      _ = 6*R^200 := by ring
      _ < R*R^200 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ R^210 := by rw [← pow_succ'];exact Nat.pow_le_pow_right rp (by decide)
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum e).trans_eq
  rw [sum_const,nsmul_eq_mul,show I.card = R^99 by simp [I,Nat.card_Icc]]
  push_cast
  field_simp

theorem discard_d (rp : 0<R) :
    (((range (R^25)).filter fun d => d < R^20 ∨ R ∣ d).card:ℝ) ≤
    2*((R^25:ℕ):ℝ)/(R:ℝ) := by
  have sub : ((range (R^25)).filter fun d => d < R^20 ∨ R ∣ d) ⊆
      range (R^20) ∪ (range (R^24)).image (R*·) := by
    intro d hd
    obtain ⟨ht,v⟩ := mem_filter.mp hd
    rcases v with l|⟨k,rfl⟩
    · exact mem_union_left _ (mem_range.mpr l)
    refine mem_union_right _ (mem_image.mpr ⟨k,mem_range.mpr ?_,rfl⟩)
    have u := mem_range.mp ht
    rw [pow_succ'] at u
    exact Nat.lt_of_mul_lt_mul_left u
  apply (Nat.cast_le.mpr (((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (le_refl _) card_image_le))).trans
  rw [card_range,card_range,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    pow_succ' (R:ℝ) 24,mul_left_comm, mul_div_cancel_left₀ _ (by positivity)]
  linarith only [show (R:ℝ)^20 ≤ R^24 by exact_mod_cast Nat.pow_le_pow_right rp (by decide : 20≤24)]

end
end Niceness.Audit.UpperSlope
