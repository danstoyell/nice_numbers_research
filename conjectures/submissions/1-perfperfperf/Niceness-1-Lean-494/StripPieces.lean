import StripRegion

noncomputable section
namespace Niceness.Audit.StripLayout
open Finset AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
variable {b s L u p : ℕ} [NeZero b] {f : Family b}

abbrev gap (p u : ℕ) := p+4*step u

omit [NeZero b] in
theorem Scale.limits (l : Scale (rootLen b) u p) (pow : b ∈ powTwoFamily) (hs : (band b s).Nonempty) :
    rootLen b + gap p u ≤ s ∧ s+ (2*rootLen b + gap p u) ≤ b := by
  obtain ⟨m,hm⟩ := hs
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
  have h := Joint.legal_bands pow h₁
  dsimp only at h
  have := l.right
  have := l.sp
  unfold gap
  omega

theorem Scale.factor_eq (l : Scale (rootLen b) u p) (hf : ∀ i, Contour.Bounded (f i))
    (pow : b ∈ powTwoFamily) (hs : (band b s).Nonempty) (n : ℕ) :
    factors s (region b s (rootLen b) u p) f n =
      rawAI b (2*p) (low (rootLen b) u p 2-2*p) 2 n (Core.weights 0 f hf) *
      rawAI b (2*p) (low (rootLen b) u p 3-2*p) 3 n (Core.weights s f hf) := by
  obtain ⟨x,y⟩ := l.limits pow hs
  have := l.right
  unfold gap at x y
  rw [← square_eq hf n (s:=s) (by norm_num [low];omega) (by omega),
    ← cube_eq hf n (s:=s) (by norm_num [low];omega)]
  unfold factors
  exact (prod_filter_mul_prod_filter_not _ _ _).symm

omit [NeZero b] in
theorem raw_split (w : WeightsAI b) (n j m p q h : ℕ) (pq : 2*p ≤ q) (qh : q ≤ h) (hm : h ≤ m) :
    rawAI b 0 m j n w = rawAI b 0 p j n w *
      (rawAI b p (2*p-p) j n w * (rawAI b (2*p) (q-2*p) j n w *
        rawAI b q (h-q) j n w)) * rawAI b h (m-h) j n w := by
  rw [part_endAI w n j (show p+((2*p-p)+((q-2*p)+(h-q))) = h by omega) hm,
    part_joinAI w p,show p+(2*p-p)=2*p by omega,part_joinAI w (2*p),Nat.add_sub_of_le pq]

def central (hf : ∀ i, Contour.Bounded (f i)) (s L u p n : ℕ) :=
  let w := Core.weights 0 f hf
  let h := Core.weights s f hf
  (rawAI b p (2*p-p) 2 n w * rawAI b (low L u p 2) (high L u p 2 - low L u p 2) 2 n w) *
  (rawAI b p (2*p-p) 3 n h * rawAI b (low L u p 3) (high L u p 3 - low L u p 3) 3 n h)

end Niceness.Audit.StripLayout
