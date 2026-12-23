import WeylQuadratic

/-!
# Detecting the two frequencies simultaneously

Instead of an inverse theorem for cubic polynomials followed by a quadratic
recurrence theorem, difference in the shift variable first. This leaves
quadratic sums on the full interval of n. The lower coefficient contains
an integral multiple of the higher one, of size at most 2N.
-/

namespace Niceness.Audit.Weyl
open Finset JointHeight
open Niceness.C3 (turnZ)
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {K α A₂ A₃ u v : ℝ} {k₂ k₃ : ℤ} {N B M i z : ℕ}

theorem difference_formula (hb : 0 < (B:ℝ)) (h₂ : 0 < A₂) (h₃ : 0 < A₃)
    (α : ℝ) (k₂ k₃ : ℤ) (n : ℝ) (i z : ℕ) :
    let P := phase B α A₂ A₃ k₂ k₃
    let a := (3*(k₃:ℝ)/A₃) * (i-z:ℝ)
    let c := (2*(k₂:ℝ)/A₂) * (i-z:ℝ)
    P (n+B*i) - P (n+B*z) =
      quadratic a (c + (B*(i+z):ℕ)*a) (P (B*i) - P (B*z)) n := by
  dsimp only
  unfold phase quadratic
  push_cast
  field_simp
  ring

theorem unshear {a c : ℝ} {q H : ℕ} (hk : 100 ≤ K) (hn : 0 < (N:ℝ))
    (hh : (H:ℝ) ≤ 2*N) (ha : NearInteger (q*a) ((K^3)^18/N^2))
    (hc : NearInteger (q*(c+H*a)) ((K^3)^32/N)) :
    NearInteger (q*c) (K^97/N) ∧ NearInteger (q*a) (K^97/N^2) := by
  have kp : 0 < K := by linarith
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr⟩ := hc
  refine ⟨⟨r-H*p,?_⟩,p,hp.trans ?_⟩
  · rw [show q*c-((r-H*p:ℤ):ℝ) = (q*(c+H*a)-r)-H*(q*a-p) by push_cast; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,Nat.abs_cast]
    apply (add_le_add hr (mul_le_mul hh hp (abs_nonneg _) (by positivity))).trans
    field_simp
    linarith only [bigpower hk (by decide : 1 ≤ 42), absorb hk
      (by norm_num : (3:ℝ)≤100) (by decide : 42 < 43)]
  rw [← pow_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact grow hk (by decide : 3*18 ≤ 97)

def Detect (K u v : ℝ) (N z i q : ℕ) : Prop :=
  0 < q ∧ (q:ℝ) ≤ K^21 ∧
  NearInteger (q*(u*((i:ℝ)-z))) (K^97/N) ∧
  NearInteger (q*(v*((i:ℝ)-z))) (K^97/N^2)

theorem pair_detect (hk : 100 ≤ K) (hn : K^200 ≤ N) (hl : (B:ℝ)*M ≤ N)
    (hi : i ∈ range M) (hz : z ∈ range M)
    (hb : 0 < (B:ℝ)) (h₂ : 0 < A₂) (h₃ : 0 < A₃)
    (h : (N:ℝ) ≤ K^3 * ‖∑ n ∈ range N, turnZ
      (phase B α A₂ A₃ k₂ k₃ (n+B*i) - phase B α A₂ A₃ k₂ k₃ (n+B*z))‖) :
    ∃ q : ℕ, Detect K (2*(k₂:ℝ)/A₂) (3*(k₃:ℝ)/A₃) N z i q := by
  have np : 0 < (N:ℝ) := by linarith only [bigpower hk (by decide : 1 ≤ 200),hn]
  have hn' : (K^3)^60 ≤ N := by rw [← pow_mul]; exact (grow hk (by decide)).trans hn
  have hh : ((B*(i+z):ℕ):ℝ) ≤ 2*N := by
    push_cast
    have e : (i:ℝ)+z ≤ M+M := by
      exact_mod_cast Nat.add_le_add (mem_range.mp hi).le (mem_range.mp hz).le
    linarith only [mul_le_mul_of_nonneg_left e hb.le,hl]
  simp only [difference_formula hb h₂ h₃ α k₂ k₃ _ i z] at h
  obtain ⟨q,qp,qu,qa,qc⟩ := quadratic_inverse (bigpower hk (by decide : 1≤3)) hn' h
  exact ⟨q,qp,by rw [← pow_mul] at qu; exact qu,unshear hk np hh qa qc⟩

theorem common_multiplier {S : Finset ℕ} (hk : 100 ≤ K) (hcard : (M:ℝ) ≤ K^3*S.card)
    (h : ∀ i ∈ S, ∃ q : ℕ, Detect K u v N z i q) (hm : 0 < (M:ℝ)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^21 ∧
      ∃ T ⊆ S, (M:ℝ) ≤ K^25*T.card ∧ ∀ i ∈ T, Detect K u v N z i q := by
  have kp : 0 < K := by linarith
  let Q := range (⌊K^21⌋₊+1)
  let T := fun q => S.filter (fun i : ℕ => Detect K u v N z i q)
  have hsub : S ⊆ Q.biUnion T := by
    intro i hi
    obtain ⟨q,hq⟩ := h i hi
    exact mem_biUnion.mpr ⟨q,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hq.2.1)),mem_filter.mpr ⟨hi,hq⟩⟩
  have hq : (Q.card:ℝ) ≤ K^22 := by
    simp only [Q,card_range,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ K^21 by positivity),bigpower hk (by decide : 1≤21),
      absorb hk (by norm_num : (2:ℝ)≤100) (by decide : 21 < 22)]
  obtain ⟨q,_,hmax⟩ := Q.exists_max_image (fun q => (T q).card)
    (nonempty_range_iff.mpr (by omega))
  have b : (M:ℝ) ≤ K^25*(T q).card := by
    have t : S.card ≤ Q.card * (T q).card := by
      apply ((card_le_card hsub).trans card_biUnion_le).trans
      simpa using sum_le_card_nsmul Q (fun p => (T p).card) (T q).card hmax
    have t' : (S.card:ℝ) ≤ Q.card*(T q).card := by exact_mod_cast t
    calc
      _ ≤ K^3 * S.card := hcard
      _ ≤ K^3 * (K^22 * (T q).card) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact t'.trans (mul_le_mul_of_nonneg_right hq (by positivity))
      _ = _ := by rw [← mul_assoc,← pow_add]
  have good : ∀ i ∈ T q, Detect K u v N z i q := fun _ hi => (mem_filter.mp hi).2
  obtain ⟨i,hi⟩ : (T q).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,mul_zero] at b
    exact hm.not_ge b
  exact ⟨q,(good i hi).1,(good i hi).2.1,T q,filter_subset _ _,b,good⟩

end
end Niceness.Audit.Weyl
