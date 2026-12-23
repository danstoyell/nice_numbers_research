import ManyDefect
import ManyCombined

/-!
# Product test after removal of bounded-cost masks and scalar cutoffs
The only term involving the sparse product is an averaged discrepancy.
The target term uses the actual packet and its given digit masks.
-/

noncomputable section
namespace Niceness.Audit.Many
open Finset Real Row FloorRow AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {U X : Type} [Fintype U] [Nonempty U] [Fintype X] {R M r b : ℕ} [NeZero b]
    {h : U → ℤ} {P : X → Polynomial ℝ} {S : Set ℤ}
    {f : ℤ → ℂ} {A : ℤ → ℂ} {C B : ℝ} {w : X → Fin b → ℂ}

theorem to_packet {p : LawAE} (hs : Samples p h) (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hM : 4*(M:ℝ)/R ≤ 1) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : unitAE f) (ha : Scalar B A) (ha' : Mask (fun _ => A : Unit → ℤ → ℂ) S)
    (hB : 1 ≤ B) (hc : 0 ≤ C) (hw' : ∀ i, Cost r C (w i))
    (l : List (StageAE R)) (hl : l ≠ [])
    (he : endpoint (4 + Depth.totalDirections r) * (4*M/R) ≤ 1)
    {t m : ℕ} {κ D : ℝ} {T : Finset (Fin b)} {v : Fin b → Fin b → ℂ}
    (hpp : PacketSmall t κ D T v) {g : Carry.Masks b}
    (hg : ∀ i, Contour.Bounded (g i)) (I : Finset ℕ) (hI : I ⊆ range m)
    (hk : κ*b ≤ I.card) (hfg : ∀ j ∈ I, ∃ i ∈ T, g j = v i)
    (L : List (LinkAE (Fin (b^m)))) (ht : L.length+1 ≤ t)
    (hL : List.replicate (4 + Depth.totalDirections r) p ++ l.map StageAE.law = L.map LinkAE.p) :
    let k := 4 + Depth.totalDirections r
    let n := k + l.length
    ‖𝔼 z : Fin R, (∏ i, w i (readDigit b (P i) z.val)) *
        (A z.val * fullAE f l z.val)‖ ^ (2^n) ≤
      (C ^ Fintype.card X * B)^(2^n) *
        (√(costAE L) * exp (-D*b)^(2^L.length) + discrepancy R L f (Carry.packet m g) +
          2^k * budgetAE l + 4^(2^l.length) * (endpoint k * (4*M/R))) := by
  intro k n
  have hB₀ := zero_le_one.trans hB
  have hn : L ≠ [] := by
    have eq := congrArg List.length hL
    simp only [List.length_append,List.length_replicate,List.length_map] at eq
    intro hem
    rw [hem,List.length_nil] at eq
    omega
  apply (mixed hs hp hw hR hM hh hf ha ha' hB hc hw' l hl he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hL]
  exact add_le_add_left (add_le_add_left (packet_cube hpp hg I hI hk hfg L hn ht R f) _) _

end Niceness.Audit.Many
