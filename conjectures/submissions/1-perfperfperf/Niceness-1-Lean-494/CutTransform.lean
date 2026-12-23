import GridRestore
noncomputable section
namespace Niceness.SparseWork
open Finset Real C3 Audit.Joint
open scoped ComplexConjugate
variable {b a m k : ℕ} {p : Params}

abbrev Masks := ℕ → ℕ → ℂ
def cap (b : ℕ) (f : Masks) : Prop := ∀ i, ∀ d < b, ‖f i d‖ ≤ 1

theorem cap_digits (hb : 0 < b) {f : Masks} (hc : cap b f) (l n : ℕ) :
    ‖digitsAJ b l f n‖ ≤ 1 := by
  rw [digitsAJ,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hc i _ (Nat.mod_lt _ hb)

theorem sample_cap (hb : 0 < b) {f : Masks} (hc : cap b f) (l : ℕ) (x : ℝ) :
    ‖sampleAK b l f x‖ ≤ 1 :=
  probe_unit (pow_pos hb l) (f := digitsAJ b l f) (fun n _ => cap_digits hb hc l n) x

theorem sample_prod (hb : 0 < b) (f : Masks) (l : ℕ) (x : ℝ) :
    sampleAK b l f x = ∏ i ∈ range l, normalizedAK b (f i) (-x*b^i) := by
  unfold sampleAK
  simp_rw [← turn_neg,← neg_mul]
  rw [transformAJ hb,Nat.cast_pow]
  simp only [normalizedAK,prod_div_distrib,prod_const,card_range]

theorem sample_split (hb : 0 < b) (a m : ℕ) (f : Masks) (x : ℝ) :
    sampleAK b (a+m) f x = sampleAK b a f x *
      sampleAK b m (fun i => f (a+i)) (x*b^a) := by
  rw [sample_prod hb,sample_prod hb,sample_prod hb,prod_range_add]
  simp only [pow_add,← mul_assoc,neg_mul]

def ends (b a m : ℕ) (f : Masks) (x : ℝ) :=
    sampleAK b a f x * sampleAK b a (fun i => f (a+m+i)) (x*b^(a+m))

theorem ends_cap (hb : 0 < b) {f : Masks} (hc : cap b f) (a m : ℕ) (x : ℝ) :
    ‖ends b a m f x‖ ≤ 1 := by
  rw [ends,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sample_cap hb hc _ _)).trans
    (sample_cap hb (fun i => hc (a+m+i)) _ _)

theorem sample_ends (hb : 0 < b) (a m : ℕ) (f : Masks) (x : ℝ) :
    sampleAK b (a+m+a) f x = ends b a m f x *
      sampleAK b m (fun i => f (a+i)) (x*b^a) := by
  rw [sample_split hb,sample_split hb a m,ends]
  ring

theorem sample_agree (hb : 0 < b) {f g : Masks} (x : ℝ)
    (h : ∀ i < m, f i = g i) : sampleAK b m f x = sampleAK b m g x := by
  rw [sample_prod hb,sample_prod hb]
  exact prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem tone_extract (hb : 0 < b) (f : Masks) (x θ : ℝ) :
    sampleAK b (a+m+a) (toneAL b a m f θ) x =
      ends b a m f x * echo (b^m) θ (x*b^a) := by
  rw [sample_ends hb]
  congr 1
  · unfold ends
    congr 1
    · apply sample_agree hb
      intro i hi
      simp [toneAL,spliceAL,show ¬a ≤ i by omega]
    · apply sample_agree hb
      intro i hi
      simp [toneAL,spliceAL]
  · rw [sample_agree hb (g := fun i => betaAL (θ*b^i)) _ (by
      intro i hi
      simp [toneAL,spliceAL,hi])]
    unfold sampleAK echo probe
    congr 1
    apply sum_congr rfl
    intro n hn
    rw [digit_phaseAL,Nat.mod_eq_of_lt (mem_range.mp hn)]
    rfl

end Niceness.SparseWork
