import TierInverse
import BridgeInput
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint
open scoped Classical
variable {w b k L W L₂ L₃ : ℕ}

def costCut (I : Finset ℕ) (k L i : ℕ) :=
  badAK (flagAK I) k L i + badAK (revAK L I) k L i

theorem cost_cut (I : Finset ℕ) (h : W ≤ L) :
    ∑ i ∈ range W, costCut I k L i ≤ 2*(k*I.card) := by
  apply (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans
  obtain ⟨a,b⟩ := massAK I L
  have x := (chargeAK (flagAK I) k L (Nat.zero_add L)).trans (Nat.mul_le_mul_left k a)
  have y := (chargeAK (revAK L I) k L (Nat.zero_add L)).trans (Nat.mul_le_mul_left k b)
  simpa only [costCut,sum_add_distrib,hitsAK,zero_add,two_mul] using Nat.add_le_add x y

theorem good_cut {I : Finset ℕ} (hw : w ≤ L) (h : costCut I k L w = 0) : thinAK I k L w := by
  intro j hj
  simp only [costCut,badAK,Nat.add_eq_zero_iff] at h
  constructor
  · by_contra! hn
    rw [ite_eq_left (show ∃ n, w+n ≤ L ∧ n < k*hitsAK (flagAK I) w n from
      ⟨j,by omega,hn⟩)] at h
    omega
  · by_contra! hn
    rw [ite_eq_left (show ∃ n, w+n ≤ L ∧ n < k*hitsAK (revAK L I) w n from
      ⟨j,by omega,hn⟩)] at h
    omega

theorem choose_cut (I J : Finset ℕ) (h₂ : W ≤ L₂) (h₃ : W ≤ L₃)
    (hsize : 2*(k*I.card)+2*(k*J.card) < W) :
    ∃ w < W, thinAK I k L₂ w ∧ thinAK J k L₃ w := by
  have hx := add_le_add (cost_cut (k:=k) I h₂) (cost_cut (k:=k) J h₃)
  rw [← sum_add_distrib] at hx
  by_contra! he
  have ht : (∑ _i ∈ range W, (1:ℕ)) ≤
      ∑ i ∈ range W, (costCut I k L₂ i + costCut J k L₃ i) := by
    apply sum_le_sum
    intro i hi
    by_contra! h
    have h1 := good_cut ((mem_range.mp hi).le.trans h₂) (by omega : costCut I k L₂ i = 0)
    have h2 := good_cut ((mem_range.mp hi).le.trans h₃) (by omega : costCut J k L₃ i = 0)
    exact he i (mem_range.mp hi) h1 h2
  rw [sum_const,card_range,smul_eq_mul,mul_one] at ht
  omega

theorem flags_cut {I : Finset ℕ} {a m : ℕ} (h : thinAK I k L w)
    (hs : L = w+(a+m+a)+w) :
    sparseAL (a+m+a) k (fun i => flagAK I (w+i)) := by
  have ht := flagsAL h (by omega)
  rwa [show L-2*w = a+m+a by omega] at ht

end Niceness.SparseWork
