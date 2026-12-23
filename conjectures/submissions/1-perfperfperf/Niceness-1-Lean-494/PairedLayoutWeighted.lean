import PairedLayoutF
import PairedFreeze
import PairedNormalize
import UpperLayoutCanonical

/-! Returning a central row estimate to the original normalized weighted band. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

variable {b L u j t a s r : ℕ} [NeZero b] {f : Family b} {B : ℝ}

def central (hf : ∀ i, Contour.Bounded (f i)) (s L u n : ℕ) :=
  rawAI b (low L u) (span L u 2) 2 n (Core.weights 0 f hf) *
  rawAI b (low L u) (span L u 3) 3 n (Core.weights s f hf)

def signal (u s : ℕ) (f : Family b) (W E : ℤ → ℂ) (n : ℤ) :=
  W n * factors s (strip b s (rootLen b) u) f n * E n

theorem Scale.identify (l : Scale (rootLen b) u) (hf : ∀ i, Contour.Bounded (f i))
    (pow : b ∈ powTwoFamily) (hs : (band b s).Nonempty) (hb : 1000≤b)
    (W E : ℤ → ℂ) (he : ∀ n : ℕ, E n = central hf s (rootLen b) u n) (ξ : ℝ) :
    (∑ n ∈ range (b^rootLen b), (if len b (n^2)=s then
      W n * Contour.wordProduct f (sample b (word b 2 3 n)) else 0) *
      Weyl.interval b n * Niceness.C3.turnZ (ξ*n)) =
    Paired.raw (P₀ b (rootLen b) u) (P b (rootLen b) u*R b u)
      (lowAI (Core.weights 0 f hf) (Core.weights s f hf) (low (rootLen b) u))
      (topAI (Core.weights 0 f hf) (Core.weights s f hf) (step u) (Core.band_test s))
      (signal u s f W E) ξ := by
  rw [Paired.raw,l.total]
  apply sum_congr rfl
  intro n hn
  have z := l.room
  let w := Core.weights 0 f hf
  let h := Core.weights s f hf
  let L := rootLen b
  have a := l.high₂
  have c := l.high₃
  have v : low L u+(span L u 3+3*step u) = 2*L+step u := by
    unfold high base at c
    unfold L;omega
  simp only [signal,he,central,l.factor_eq hf pow hs,topAI,lowAI,P₀,part_lowAI,part_rawAI,
    show AuxNiceness.rootLen b=rootLen b from rfl,
    show AuxNiceness.len = len from rfl,Core.band_test,Weyl.interval]
  by_cases e : len b (n^2)+len b (n^3)=b
  · obtain ⟨x,y⟩ := roomAI (by omega : 18≤b) (by omega : 40*step u≤rootLen b) (mem_range.mp hn) e
    simp only [e,↓reduceIte,mul_one]
    by_cases d : len b (n^2)=s
    · rw [ite_eq_left d,ite_eq_left d,SparseWork.original_formula (by omega) e (Core.represents f)]
      have low_eq (m : WeightsAI b) (i j : ℕ) : partAI m 0 i (n^j) = rawAI b 0 i j n m := by
        simpa using part_rawAI m 0 i n j
      have we : w.f=Core.extend f := by funext i; simp [w,Core.weights]
      have he : h.f=SparseWork.skip (Core.extend f) s := rfl
      rw [d,← we]
      rw [show SparseWork.skip w.f s=h.f from by rw [we,he],← Core.raw_eq w,← Core.raw_eq h,
        low_eq _ _ 2,low_eq _ _ 3]
      rw [show AuxNiceness.len=len from rfl,show AuxNiceness.rootLen=rootLen from rfl] at x y
      rw [d] at x
      rw [part_endAI w n 2 a x,part_endAI h n 3 v y,part_joinAI h _ (span L u 3) (3*step u)]
      unfold high at c
      rw [c]
      rw [show AuxNiceness.C3.turnZ=Niceness.C3.turnZ from rfl]
      unfold w h L
      ring
    simp [d]
  simp [e]

theorem signal_bound (hf : ∀ i, Contour.Bounded (f i)) (u s : ℕ)
    (W E : ℤ → ℂ) (hw : ∀ n, ‖W n‖≤1) (he : ∀ n : ℕ, ‖E n‖≤1)
    (n : ℕ) : ‖signal u s f W E n‖≤1 := by
  apply bounded_mulAI _ (he n)
  apply bounded_mulAI (hw n)
  rw [factors,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _)

theorem Scale.weighted_bound (l : Scale (rootLen b) u) (hf : ∀ i, Contour.Bounded (f i))
    (pow : b ∈ powTwoFamily) (hs : (band b s).Nonempty) (hb : 1000≤b)
    (hu : exp ((B+10)*b) ≤ ((b^u:ℕ):ℝ))
    (W E : ℤ → ℂ) (hw : ∀ n, ‖W n‖≤1)
    (he : ∀ n : ℕ, E n = central hf s (rootLen b) u n)
    (bound : Paired.meanBound (P b (rootLen b) u) (P₀ b (rootLen b) u) (R b u)
      ((R b u)^5) (Y b u) (signal u s f W E) (exp (-(B+10)*b)^4)) :
    ‖weighted s f W‖ ≤ exp (-B*b)*(A b).card := by
  rw [weighted,band,sum_filter]
  apply le_trans _ (normalize l pow hb hu)
  apply Weyl.sieve_bound (by omega : 2≤b)
  intro ξ
  rw [l.identify hf pow hs hb W E he]
  have bp : 0<b := by omega
  have rp : 0<R b u := by unfold R;positivity
  have h : step u ≤ rootLen b := by have := l.room;omega
  let w := Core.weights 0 f hf
  let k := Core.weights s f hf
  have hz (x y : ℕ) : ‖Core.band_test s x y‖ ≤ 1 := by unfold Core.band_test;split <;> simp
  have hc (n : ℕ) : ‖E n‖ ≤ 1 := by
    rw [he,central]
    exact bounded_mulAI (UpperLayout.raw_cap _ _ _ _ _) (UpperLayout.raw_cap _ _ _ _ _)
  obtain ⟨m,hm⟩ := dvd_trans (l.cell b) (show P₀ b (rootLen b) u ∣ P b (rootLen b) u by
    rw [l.period];exact dvd_mul_left _ _)
  have eq : P b (rootLen b) u*R b u = P₀ b (rootLen b) u*(R b u)^100 := by
    rw [l.period];ring
  have htop : (jumpsY (P b (rootLen b) u*R b u) (topAI w k (step u) (Core.band_test s))).card ≤
      b^(rootLen b-step u+2) := by
    rw [l.total];exact top_jumpsAI _ _ (by omega) h _
  have hz' (n) : ‖topAI w k (step u) (Core.band_test s) n‖ ≤ 1 := by
    simp only [topAI]
    split
    · exact bounded_mulAI (bounded_mulAI (hz _ _) (part_capAI _ _ _ _)) (part_capAI _ _ _ _)
    simp
  have hl' (n) : ‖lowAI w k (low (rootLen b) u) n‖ ≤ 1 :=
    bounded_mulAI (part_capAI _ _ _ _) (part_capAI _ _ _ _)
  refine (Paired.preliminary (S:=(R b u)^5) (R:=R b u) (y:=exp (-(B+10)*b))
     (by unfold Y;positivity) hm (by unfold P₀;positivity) (l.cell b)
    eq (Nat.pow_le_pow_right rp (by decide)) (by positivity)
    hl' hz'
    (signal_bound hf u s W E hw hc) ξ (by positivity) bound).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htop) (by positivity)) le_rfl

end Niceness.Audit.PairedLayout
