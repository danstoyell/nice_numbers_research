import AssembleCut
import GuardScales
import BridgeConclusion
import PermFar

noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit Audit.Joint
variable {b s n ℓ : ℕ} {p : Params}

theorem all_lengths (hf : b ∈ powTwoFamily) (h : n ∈ A b) (y : ℕ) (hy : y ∈ A b) :
    len b (y^2) = len b (n^2) ∧ len b (y^3) = len b (n^3) := by
  have a := legal_bands hf h
  have c := legal_bands hf hy
  dsimp only at a c
  omega

set_option maxHeartbeats 1000000 in
theorem bridge_at (hc : p.C₀ = rate) (h0 : 0 < p.η) (hη : p.η ≤ 1/20)
    (hf : b ∈ powTwoFamily) (hb : 400000000 ≤ b) (he : b=2^s)
    (hsize : 10 ≤ p.η*b) (cheap : priceAL s^(4*depth) ≤ (b:ℝ))
    (hl : (ℓ:ℝ) ≤ p.η/20*b) (hℓ : height p b ^ 40 ≤ b^ℓ)
    (hblock : (height p b+1)^4 ≤ b^ℓ) (hn : n ∈ A b)
    {f g : Masks} (h₂ : FewMasks b (len b (n^2)) (density p) f)
    (h₃ : FewMasks b (len b (n^3)) (density p) g) :
    ‖∑ y ∈ Circle.band b (len b (n^2)),
        compareAt p b (len b (n^2)) (len b (n^3)) f g y‖ ≤ exp (-101*b)*(A b).card := by
  obtain ⟨hf₂,I,_,hI,hq₂⟩ := h₂
  obtain ⟨hf₃,J,_,hJ,hq₃⟩ := h₃
  obtain ⟨hguard,hg,hcost⟩ := choose_guard h0 hη (by omega) hsize hl hI hJ
  have hd := legal_bands hf hn
  dsimp only at hd
  obtain ⟨w,hw,tc,td⟩ := choose_cut I J (L₂ := len b (n^2)) (L₃ := len b (n^3))
    (by omega) (by omega) hcost
  let a := guard p b - w
  let m := len b (n^2)-2*guard p b
  let l := len b (n^3)-2*guard p b
  have hlen : len b (n^2) = w+(a+m+a)+w := by unfold a m; omega
  have hlen' : len b (n^3) = w+(a+l+a)+w := by unfold a l; omega
  have hlen'' (y) (hy : y ∈ A b) :
      len b (y^2) = w+(a+m+a)+w ∧ len b (y^3) = w+(a+l+a)+w :=
    ⟨(all_lengths hf hn y hy).1.trans hlen,(all_lengths hf hn y hy).2.trans hlen'⟩
  have hbase := height_min hc (by omega : 2 ≤ b)
  have hh : 2 ≤ height p b := by
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    exact_mod_cast (show (2:ℝ) ≤ height p b by linarith [add_one_le_exp (100000000*b)])
  have hpow {u : ℕ} (hu : ℓ ≤ u) : height p b ^ 40 ≤ b^u :=
    hℓ.trans (Nat.pow_le_pow_right (by omega) hu)
  have ha : height p b ^ 40 ≤ b^a := hpow (by unfold a; omega)
  have hm : 2*ℓ ≤ m := by unfold m;omega
  have hu : 2*ℓ ≤ l := by unfold l;omega
  obtain ⟨u,hc₂⟩ := make_rows hf (by omega) he cheap hh ha (hpow (by omega)) hblock hm hf₂ hq₂ tc hlen
  obtain ⟨v,hc₃⟩ := make_rows hf (by omega) he cheap hh ha (hpow (by omega)) hblock hu hf₃ hq₃ td hlen'
  have hband : Circle.band b (len b (n^2)) = A b :=
    filter_true_of_mem fun y hy => (all_lengths hf hn y hy).1
  rw [hband,hlen,hlen']
  exact apply_rows hf hb hbase (by omega) hlen'' (by unfold a;omega)
    (by omega) (by omega) hf₂ hf₃ hc₂ hc₃

theorem bridge_input (hc : p.C₀ = rate) (h0 : 0 < p.η) (hη : p.η ≤ 1/20) :
    BridgeInput p (density p) := by
  obtain ⟨N,hN⟩ := choose_length hc h0
  obtain ⟨M,hM⟩ := cheapAL depth
  obtain ⟨L,hL⟩ := exists_nat_gt (10/p.η)
  refine ⟨max (2^M) (N+L+400000000),?_⟩
  intro b hf hb n hn f g h₂ h₃
  obtain ⟨hpow,hmin⟩ := max_le_iff.mp hb
  obtain ⟨s,_,_,he⟩ := id hf
  have hs : M ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hpow.trans_eq he)
  have hcheap : priceAL s^(4*depth) ≤ (b:ℝ) := by rw [he,Nat.cast_pow,Nat.cast_ofNat]; exact hM s hs
  have hsize : 10 ≤ p.η*b := by
    rw [mul_comm,← div_le_iff₀ h0]
    exact hL.le.trans (by exact_mod_cast (by omega : L ≤ b))
  obtain ⟨ℓ,hl,hℓ,hblock⟩ := hN b (by omega)
  exact bridge_at hc h0 hη hf (by omega) he hsize hcheap hl hℓ hblock hn h₂ h₃

theorem sparse_comparison (hc : p.C₀ = rate) (h0 : 0 < p.η) (hη : p.η ≤ 1/20) :
    Circle.SparseEstimate p (density p) :=
  sparse_of_bridge h0.le hη (bridge_input hc h0 hη)

end Niceness.SparseWork
#print axioms Niceness.SparseWork.sparse_comparison
