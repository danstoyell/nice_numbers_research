import UpperLayoutScale
import MiddleWord
import BucketRow

/-!
# Splitting the canonical digit product

The base period is P and the first cubic factor above that period has
R^23 words. The high factor uses the monotone cuts of AuxSelection
at parameter 200g for both powers.
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
variable {b L g t : ℕ}

def central (f h : WeightsAI b) (L g n : ℕ) : ℂ :=
  rawAI b (bottom L g) (squareDigits g) 2 n f *
  rawAI b (cubeStart L g) (cubeDigits L g) 3 n h

def low (f h : WeightsAI b) (L g : ℕ) := lowAI f h (bottom L g)

def bridge (h : WeightsAI b) (L g : ℕ) := partAI h (bottom L g) (23*g)

def high (f h : WeightsAI b) (g : ℕ) (G : ℕ → ℕ → ℂ) := topAI f h (200*g) G

theorem Scale.jumps (l : Scale (rootLen b) g t) (hb : 18≤b) (f h : WeightsAI b)
    (G : ℕ → ℕ → ℂ) :
    (jumpsY (period b (rootLen b) g * (b^g)^20) (high f h g G)).card ≤
      (period b (rootLen b) g * (b^g)^20 / (b^g)^200)*b^2 := by
  have ro := l.room
  have e : 200*g ≤ rootLen b := by omega
  have eq : b^rootLen b / (b^g)^200 = b^(rootLen b-200*g) := by
    rw [← pow_mul,mul_comm g]
    have v : b^rootLen b = b^(rootLen b-200*g)*b^(200*g) := by rw [← pow_add,Nat.sub_add_cancel e]
    rw [v,Nat.mul_div_cancel _ (pow_pos (by omega : 0<b) _)]
  rw [l.total,eq,← pow_add]
  exact top_jumpsAI f h hb e G

variable [NeZero b]

theorem raw_cap (f : WeightsAI b) (a m r n : ℕ) : ‖rawAI b a m r n f‖ ≤ 1 := by
  rw [← part_rawAI]
  exact part_capAI f _ _ _

theorem central_cap (f h : WeightsAI b) (L g n : ℕ) : ‖central f h L g n‖ ≤ 1 := by
  rw [central,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (raw_cap f _ _ _ _)).trans (raw_cap h _ _ _ _)

theorem low_cap (f h : WeightsAI b) (L g n : ℕ) : ‖low f h L g n‖ ≤ 1 := by
  rw [low,lowAI,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (part_capAI f _ _ _)).trans (part_capAI h _ _ _)

theorem bridge_cap (h : WeightsAI b) (L g n : ℕ) : ‖bridge h L g n‖ ≤ 1 := part_capAI h _ _ _

theorem high_cap (f h : WeightsAI b) (g : ℕ)
    (G : ℕ → ℕ → ℂ) (hg : ∀ i j, ‖G i j‖ ≤ 1) (n : ℕ) : ‖high f h g G n‖ ≤ 1 := by
  simp only [high,topAI]
  split_ifs
  · rw [norm_mul,norm_mul]
    apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (part_capAI h _ _ _)).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) (part_capAI f _ _ _)).trans (hg _ _)
  simp

def expansion (f h : WeightsAI b) (L g : ℕ) (G : ℕ → ℕ → ℂ) (ξ : ℝ) :=
  ∑ n ∈ range (period b L g * (b^g)^20), high f h g G n *
    Bucket.product (period b L g) ((b^g)^23) (bridge h L g) (low f h L g)
      (fun n => AuxNiceness.C3.turnZ (ξ*n)*central f h L g n) n

theorem Scale.canonical (l : Scale (rootLen b) g t) (hb : 18≤b) (f h : WeightsAI b)
    (G : ℕ → ℕ → ℂ) (ξ : ℝ) :
    canonicalAI f h G ξ = expansion f h (rootLen b) g G ξ := by
  unfold expansion
  rw [l.total]
  apply sum_congr rfl
  intro n hn
  have ro := l.room
  have v : (b^g)^23 = b^(23*g) := by rw [← pow_mul,mul_comm g]
  simp only [Bucket.product,central,bridge,low,high,topAI,lowAI,v,period,
    part_modAI,part_lowAI,part_rawAI]
  by_cases e : AuxNiceness.len b (n^2)+AuxNiceness.len b (n^3)=b
  · obtain ⟨x,y⟩ := roomAI hb (by omega : 40*(200*g)≤rootLen b) (mem_range.mp hn) e
    let L := rootLen b
    have a : bottom L g + squareDigits g = L+200*g := by
      unfold bottom L squareDigits;omega
    have u : bottom L g + (23*g+cubeDigits L g) = 2*L+200*g := by
      unfold bottom L cubeDigits;omega
    have c : bottom L g+23*g = cubeStart L g := by unfold bottom L cubeStart;omega
    simp only [e,↓reduceIte]
    rw [part_endAI f n 2 a x,part_endAI h n 3 u y,
      part_joinAI h _ (23*g) (cubeDigits L g),c]
    have low_eq (w : WeightsAI b) (d r : ℕ) : partAI w 0 d (n^r) = rawAI b 0 d r n w := by
      simpa using part_rawAI w 0 d n r
    rw [low_eq f _ 2,low_eq h _ 3]
    simp only [show AuxNiceness.rootLen b = rootLen b from rfl]
    ring
  simp [e]

end Niceness.Audit.UpperLayout
