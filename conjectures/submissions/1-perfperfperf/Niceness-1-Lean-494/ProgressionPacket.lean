import ProgressionMain
import UpperPair

/-! # The target term for one word and for a paired word -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid

variable {K M D T : ℕ} [NeZero K] [NeZero M]

theorem main_word (hd : M=K*D) (f : ZMod K → ℂ) (s : ℕ) (p : ℝ) :
    main hd (wordAG f p) s = Dual.gowersNorm (s+1) f ^ (2^s) := by
  have e (x : ZMod M) : powerAE (s+1) (sliceAE (embedAF hd) (wordAG f p) x) =
      powerAE (s+1) f := by
    rw [← power_shiftAE (s+1) ((⌊x.val*(K:ℝ)/M+p⌋:ℤ):ZMod K) f]
    congr 1
    funext a
    exact word_shiftAG hd p x a f
  simp only [main,e,Upper.sqrt_power,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    mul_one_div_cancel (by positivity : (Fintype.card (ZMod M):ℝ) ≠ 0),one_mul]

theorem main_pair {p q φ : ℕ → ℝ} (hφ : Upper.ArcBound T K φ)
    (hoff : Upper.Offset T K p q φ) (hd : M=K*D) (f : ZMod K → ℂ) (s : ℕ) :
    ∑ i ∈ range T, main hd (twinsAG f (p i) (q i)) s ≤
      512*T * Dual.gowersNorm (s+2) f ^ (2^(s+1)) :=
  Upper.pair_sum hφ hoff hd f s

theorem main_nonneg (hd : M=K*D) (A : ZMod M → ℂ) (s : ℕ) :
    0 ≤ main hd A s := by unfold main; positivity

end Niceness.Audit.Progression
