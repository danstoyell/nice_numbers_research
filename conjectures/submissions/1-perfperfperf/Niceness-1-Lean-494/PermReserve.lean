import PermDense

/-!
# Reserving two blocks before selecting separated pairs

Each block can contain places from both words. We average over its internal
orders by extending block permutations to all places. The extension fixes the
other block, so that the two averages multiply exactly.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

variable {P D L : Type*} [Fintype L] [DecidableEq L]

def slots (u : L ↪ P) : Finset P := univ.map u

def blockSum (F : P → D → ℂ) (u : L ↪ P) (e : P ↪ D) : ℂ :=
  ∑ σ : Equiv.Perm L, ∏ j, F (u j) (e (u (σ j)))

def blockRatio (F : P → D → ℂ) (u : L ↪ P) (e : P ↪ D) : ℂ :=
  blockSum F u e / (∏ j, F (u j) (e (u j)))

theorem blockRatio_dep (F : P → D → ℂ) (u : L ↪ P) :
    Depends (slots u) (blockRatio F u) := by
  intro e e' eq
  have h (j : L) : e (u j) = e' (u j) := eq _ (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
  simp only [blockRatio,blockSum,h]

theorem blockRatio_norm {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (u : L ↪ P) (e : P ↪ D) : ‖blockRatio F u e‖ = ‖blockSum F u e‖ := by
  simp [blockRatio,norm_prod,hf]

def rearrange (τ : Equiv.Perm P) : (P ↪ D) ≃ (P ↪ D) where
  toFun e := τ.toEmbedding.trans e
  invFun e := τ.symm.toEmbedding.trans e
  left_inv e := by ext i; change e (τ (τ.symm i)) = _; simp
  right_inv e := by ext i; change e (τ.symm (τ i)) = _; simp

omit [DecidableEq L] in
theorem rearrange_fixed (u : L ↪ P) (σ : Equiv.Perm L) (e : P ↪ D)
    (i : P) (hi : i ∉ slots u) : rearrange (σ.viaEmbedding u) e i = e i := by
  change e (σ.viaEmbedding u i) = _
  rw [Equiv.Perm.viaEmbedding_apply_of_notMem]
  rintro ⟨j,rfl⟩
  exact hi (mem_map.mpr ⟨_,mem_univ _,rfl⟩)

variable [Fintype P] [DecidableEq P] [Fintype D]

theorem reserve_one {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (u : L ↪ P) {B : Finset P} (hb : Disjoint B (slots u))
    {Z : (P ↪ D) → ℂ} (hz : Depends B Z) :
    (Fintype.card L).factorial * (∑ e : P ↪ D, term F e * Z e) =
      ∑ e : P ↪ D, term F e * (Z e * blockRatio F u e) := by
  let X := fun e => term F e * Z e
  have split (e : P ↪ D) : term F e = (∏ j, F (u j) (e (u j))) *
      (∏ i ∈ (slots u)ᶜ, F i (e i)) := by
    rw [term, ← prod_mul_prod_compl (slots u)]
    simp only [slots,prod_map]
  have each (e : P ↪ D) :
      term F e * (Z e * blockRatio F u e) =
      ∑ σ : Equiv.Perm L, X (rearrange (σ.viaEmbedding u) e) := by
    have nz : (∏ j, F (u j) (e (u j))) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ _ => unit_ne (hf _ _))
    rw [split, blockRatio, blockSum,
      show ∀ a z s : ℂ, (∏ j, F (u j) (e (u j))) * a *
        (z * (s / ∏ j, F (u j) (e (u j)))) = s * a * z from
        fun a z s => by field_simp, sum_mul, sum_mul]
    apply sum_congr rfl
    intro σ _
    have hfix := rearrange_fixed u σ e
    have hcomp : (∏ i ∈ (slots u)ᶜ, F i (rearrange (σ.viaEmbedding u) e i)) =
        ∏ i ∈ (slots u)ᶜ, F i (e i) :=
      prod_congr rfl (fun i hi => by rw [hfix i (mem_compl.mp hi)])
    have hmove (j : L) : rearrange (σ.viaEmbedding u) e (u j) = e (u (σ j)) := by
      change e (σ.viaEmbedding u (u j)) = _
      rw [Equiv.Perm.viaEmbedding_apply]
    unfold X
    rw [split, hcomp, hz _ e (fun i hi => hfix i (disjoint_left.mp hb hi))]
    simp only [hmove]
  simp only [each]
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  rfl

theorem reserve_two {F : P → D → ℂ} (hf : ∀ i d, ‖F i d‖ = 1)
    (u v : L ↪ P) (hd : Disjoint (slots u) (slots v)) :
    ((Fintype.card L).factorial:ℂ)^2 * (∑ e : P ↪ D, term F e) =
      ∑ e : P ↪ D, term F e * (blockRatio F u e * blockRatio F v e) := by
  have hu := reserve_one hf u (disjoint_empty_left _) (Z := fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one, one_mul] at hu
  rw [sq, mul_assoc, hu, reserve_one hf v hd (blockRatio_dep _ _)]

variable {p : Params} {b n : ℕ} {t : Target b}

theorem reserve_decay (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair)
    (u v : L ↪ Positions p b n) (hd : Disjoint (slots u) (slots v)) (K : ℕ)
    (hroom : 2 * (2*Fintype.card L+2*K+1) ≤ width p b n 2)
    (hsmall : 1000 * (exteriorSize p b + (2*Fintype.card L + 2*K) + 4) ≤ b)
    (hdense : ∀ a : ℕ, a < b-1 → 2*Fintype.card L+2*K < count p b n r ((a:ℝ)/(↑(b-1:ℕ):ℝ))) :
    ((Fintype.card L).factorial:ℝ)^2 * ‖fourierSum p b n t r‖ ≤
      (9999/10000:ℝ)^K * ∑ e : Orders p b n t,
        ‖blockSum (tone p b n t r) u e‖ * ‖blockSum (tone p b n t r) v e‖ := by
  let B := slots u ∪ slots v
  have cardB : B.card = 2*Fintype.card L := by
    unfold B
    rw [card_union_of_disjoint hd, slots, slots, card_map, card_map, card_univ, two_mul]
  let F := tone p b n t r
  have hf := tone_norm p b n t r
  have dep : Depends B (fun e => blockRatio F u e * blockRatio F v e) := by
    intro e e' eq
    dsimp only
    rw [blockRatio_dep _ u e e' (fun i hi => eq i (mem_union_left _ hi)),
      blockRatio_dep _ v e e' (fun i hi => eq i (mem_union_right _ hi))]
  have key := dense_weighted hb he hn hr hz r B K (by rwa [cardB]) (by rwa [cardB])
    (by rwa [cardB]) dep
  rw [← reserve_two hf u v hd, norm_mul, norm_pow, Complex.norm_natCast] at key
  simp only [F,norm_mul,blockRatio_norm hf] at key
  exact key

end Niceness.Audit.Joint.Perm
