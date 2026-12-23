import ManyCover
import ManyPacket

/-! # Packet estimates suffice before choosing any small digit threshold -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real Niceness.Audit.Circle Joint

/-- No prior structured region is required at the top of the cube. -/
def Top (P : Region) : Prop :=
  ∃ t : ℕ, ∀ lam B : ℝ, 0 < lam → 0 < B →
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      ∀ s : ℕ, ∀ f : Family b, (∀ i, Contour.Bounded (f i)) →
        ∀ S : Finset (Fin b), lam*b ≤ S.card → (∀ i ∈ S, P b s i) →
          PacketSmall t κ D S f → Bound B s f

/-- For the paired step or a strip, test only masks with bounded cost in
the prior region, up to a fixed sparse set of exceptions. -/
def Transition (P Q : Region) (r : ℕ) : Prop :=
  ∃ t : ℕ, ∃ ν : ℝ, 0 < ν ∧ ∀ lam B C : ℝ, 0 < lam → 0 < B → 1 ≤ C →
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      ∀ s : ℕ, ∀ f : Family b, (∀ i, Contour.Bounded (f i)) →
        ∀ S : Finset (Fin b), lam*b ≤ S.card → (∀ i ∈ S, Q b s i ∧ ¬ P b s i) →
        ∀ T : Finset (Fin b), (T.card:ℝ) ≤ ν*b → (∀ i ∉ T, P b s i → Cost r C (f i)) →
          PacketSmall t κ D S f → Bound B s f

variable {P Q : Region} {r : ℕ}

theorem Top.covered (hP : Top P) (h : CarryUniform) : Covered P := by
  obtain ⟨t,ht⟩ := hP
  refine ⟨t,?_⟩
  intro lam B hl hB
  obtain ⟨κ,D,hκ,hD,N,hN⟩ := ht lam B hl hB
  obtain ⟨δ,hδ,M,hM⟩ := packet_threshold h t hκ hD
  refine ⟨δ,hδ,max N M,?_⟩
  intro b hf hb inst s f hu S hs he
  exact hN b hf (max_le_iff.mp hb).1 s f hu S hs (fun i hi => (he i hi).1)
    (hM b (max_le_iff.mp hb).2 S f (fun i hi => (he i hi).2))

theorem Transition.next (hPQ : Transition P Q r) (h : CarryUniform) : Next P Q r := by
  obtain ⟨t,ν,hν,ht⟩ := hPQ
  refine ⟨t,ν,hν,?_⟩
  intro lam B C hl hB hC
  obtain ⟨κ,D,hκ,hD,N,hN⟩ := ht lam B C hl hB hC
  obtain ⟨δ,hδ,M,hM⟩ := packet_threshold h t hκ hD
  refine ⟨δ,hδ,max N M,?_⟩
  intro b hf hb inst s f hu S hs he T ht' hc
  exact hN b hf (max_le_iff.mp hb).1 s f hu S hs
    (fun i hi => ⟨(he i hi).1,(he i hi).2.1⟩) T ht' hc
    (hM b (max_le_iff.mp hb).2 S f (fun i hi => (he i hi).2.2))

theorem actual_of_packets (h : CarryUniform) {a ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (top : Top (upper ε))
    (paired : ∀ r, Transition (upper ε) (middle a) r)
    (strips : ∀ x, 0 < x → x < 1 → ∀ r, Transition (middle x) (middle (stripNext x)) r) :
    ActualMany :=
  actual_of_windows ha ha' (top.covered h) (fun r => (paired r).next h)
    (fun x hx hx' r => (strips x hx hx' r).next h)

end Niceness.Audit.Many
