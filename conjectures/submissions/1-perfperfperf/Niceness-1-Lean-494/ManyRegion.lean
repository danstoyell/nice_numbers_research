import PermActual
import ManyApprox
import Strips
import Bands

/-!
# Regional product estimates and the binary reduction

The old estimate applies on the original band before any shifts are
taken. Its threshold fixes the cost of all structured masks before the
threshold for the new target is chosen.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real Niceness.Audit.Circle Joint
open scoped Classical

abbrev Region := ∀ b : ℕ, ℕ → Fin b → Prop
abbrev Family (b : ℕ) := Fin b → Fin b → ℂ
variable {b s r t : ℕ} [NeZero b] {lam ν B d C : ℝ} {P Q : Region}

def Bound (B : ℝ) (s : ℕ) (f : Family b) : Prop :=
  ‖bandSum b s f‖ ≤ exp (-B*b) * (A b).card

def Local (P : Region) (b r : ℕ) [NeZero b] (lam B d : ℝ) : Prop :=
  ∀ s : ℕ, ∀ f : Family b, (∀ i, Contour.Bounded (f i)) →
    ∀ S : Finset (Fin b), lam*b ≤ S.card → (∀ i ∈ S, P b s i ∧ Uniform r d (f i)) →
      Bound B s f

def Prior (P : Region) (r : ℕ) : Prop :=
  ∀ lam B : ℝ, 0 < lam → 0 < B → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ,
    ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b], Local P b r lam B d

def Covered (P : Region) := ∃ r, Prior P r

def Restricted (P Q : Region) (b r t : ℕ) [NeZero b] (lam ν B d C : ℝ) : Prop :=
  ∀ s : ℕ, ∀ f : Family b, (∀ i, Contour.Bounded (f i)) →
    ∀ S : Finset (Fin b), lam*b ≤ S.card →
    (∀ i ∈ S, Q b s i ∧ ¬ P b s i ∧ Uniform t d (f i)) →
    ∀ T : Finset (Fin b), (T.card:ℝ) ≤ ν*b → (∀ i ∉ T, P b s i → Cost r C (f i)) →
      Bound B s f

def Next (P Q : Region) (r : ℕ) : Prop :=
  ∃ t : ℕ, ∃ ν : ℝ, 0 < ν ∧ ∀ lam B C : ℝ, 0 < lam → 0 < B → 1 ≤ C →
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      Restricted P Q b r t lam ν B d C

def bandLinear (b s : ℕ) : Contour.Discrepancy b (Fin b) where
  toFun f := ∑ n ∈ band b s, f (sample b (word b 2 3 n))
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

omit [NeZero b] in
theorem binary_bound {f w g : Family b} (he : ∀ i x, f i x = w i x + 2*g i x)
    (h : ∀ T : Finset (Fin b), Bound (B+2) s (Contour.branch w g T)) : Bound B s f := by
  have eq : f = (fun i x => ((1:ℝ):ℂ) * w i x + ((2:ℝ):ℂ) * g i x) := by
    funext i x
    simp [he]
  have hsum := Contour.expansion_bound (bandLinear b s) w g
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)
  change ‖bandLinear b s (Contour.wordProduct f)‖ ≤ _
  rw [eq]
  apply hsum.trans
  simp only [one_pow,mul_one]
  have hs : (∑ T ∈ (univ : Finset (Fin b)).powerset,
      2^T.card * (exp (-(B+2)*b) * (A b).card)) ≤ exp (-B*b) * (A b).card := by
    rw [←sum_mul,Contour.subset_sum,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (add_comm (1:ℝ) 2 ▸ add_one_le_exp 2 : 1+2 ≤ exp 2) b)
      (exp_pos _).le).trans_eq ?_
    rw [←exp_nat_mul,←exp_add]
    congr 1
    ring
  apply le_trans _ hs
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T) (by positivity)

theorem local_step {δ : ℝ}
    (old : Local P b r (min ν (lam/2)) (B+2) δ)
    (new : Restricted P Q b r t (lam/2) ν (B+2) d C)
    (approx : ∀ v : Fin b → ℂ, Energy.Bounded v →
      ∃ w g : Fin b → ℂ, (∀ x, v x = w x + 2*g x) ∧ Energy.Bounded w ∧ Energy.Bounded g ∧
        Cost r C w ∧ Uniform r δ g) :
    Local Q b (max r t) lam B (min δ d) := by
  intro s f hf S hs hu
  let A₀ := S.filter (P b s)
  have hmin : min ν (lam/2)*b ≤ lam/2*b :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg b)
  by_cases h : lam/2*b ≤ A₀.card
  · have hold := old s f hf A₀ (hmin.trans h) (fun i hi => by
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact ⟨hp,fun j hj hjr => ((hu i hi).2 j hj (hjr.trans (le_max_left _ _))).trans
        (min_le_left _ _)⟩)
    exact (show ‖bandSum b s f‖ ≤ _ from hold).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)))
      (Nat.cast_nonneg _))
  let S' := S.filter (fun i => ¬ P b s i)
  have hs' : lam/2*b ≤ S'.card := by
    have eq : (A₀.card:ℝ) + S'.card = S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) (p := P b s)
    linarith
  choose w g he hw hg hwc hgu using fun i => approx (f i) (hf i)
  let W := fun i => if P b s i then w i else f i
  let G := fun i => if P b s i then g i else (0 : Fin b → ℂ)
  have hW : ∀ i, Contour.Bounded (W i) := by
    intro i
    unfold W
    split
    · exact hw i
    · exact hf i
  have hG : ∀ i, Contour.Bounded (G i) := by
    intro i
    unfold G
    split
    · exact hg i
    · intro x; simp
  apply binary_bound (w := W) (g := G) (fun i x => by
    by_cases hi : P b s i
    · simpa [W,G,hi] using he i x
    · simp [W,G,hi])
  intro T
  have cap := Contour.branch_bounded hW hG T
  by_cases subset : ∀ i ∈ T, P b s i
  · by_cases large : ν*b ≤ T.card
    · apply old _ _ cap T ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg b)).trans large)
      intro i hi
      refine ⟨subset i hi,?_⟩
      simpa only [Contour.branch,ite_eq_left hi,G,ite_eq_left (subset i hi)] using hgu i
    apply new _ _ cap S' hs' _ T (le_of_not_ge large)
    · intro i hi hp
      simpa only [Contour.branch,ite_eq_right hi,W,ite_eq_left hp] using hwc i
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have hn : i ∉ T := fun ht => hp (subset i ht)
      refine ⟨(hu i hi).1,hp,?_⟩
      simp only [Contour.branch,ite_eq_right hn,W,ite_eq_right hp]
      exact fun j hj hjt => ((hu i hi).2 j hj (hjt.trans (le_max_right _ _))).trans
        (min_le_right _ _)
  push Not at subset
  obtain ⟨i,hi,hp⟩ := subset
  have zero : bandSum b s (Contour.branch W G T) = 0 := by
    apply sum_eq_zero
    intro n _
    apply prod_eq_zero (mem_univ i)
    simp [Contour.branch,hi,G,hp]
  unfold Bound
  rw [zero,norm_zero]
  positivity

theorem covered_next (hP : Covered P) (hQ : ∀ r, Next P Q r) : Covered Q := by
  obtain ⟨r,hr⟩ := hP
  obtain ⟨t,ν,hν,ht⟩ := hQ r
  refine ⟨max r t,?_⟩
  intro lam B hl hB
  obtain ⟨δ,hδ,N,hN⟩ := hr (min ν (lam/2)) (B+2) (by positivity) (by positivity)
  obtain ⟨C,hC,hc⟩ := split r hδ
  obtain ⟨d,hd,M,hM⟩ := ht (lam/2) (B+2) C (by positivity) (by positivity) hC
  refine ⟨min δ d,by positivity,max N M,?_⟩
  intro b hf hb inst
  exact local_step (hN b hf (max_le_iff.mp hb).1) (hM b hf (max_le_iff.mp hb).2) hc

end Niceness.Audit.Many
