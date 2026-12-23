import StripSingle
import StripCost

/-! # Integrated single-word estimate on retained rows -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Progression Many
open scoped Classical BigOperators

variable {b r s N R P K L T D H G d j : ℕ} [NeZero b] [NeZero K] [NeZero T]
  {I U : Finset (Fin b)} {f : Family b} {W : ℤ → ℂ} {F : ℕ → ℤ → ℂ}
  {C τ η : ℝ} {v : ZMod K → ℂ} {A : Finset ℕ}

def slope (j P T x : ℕ) : ℝ := numerator j P x/T

set_option maxHeartbeats 1500000 in
theorem fixed (hA : A ⊆ range N) (hd : T=K*D) (split : T=K^2*G)
    (l : List Block) (hl : l ≠ []) (hlen : l.length=d)
    (valid : ∀ w ∈ l, w.Valid N P R) (ps : P*R ≤ N)
    (rp : 0 < R) (hτ : 1/(R:ℝ) ≤ τ) (tu : τ ≤ 1/256)
    (kl : 1/(K:ℝ) ≤ τ) (hr : ((K*L*H:ℕ):ℝ)/R ≤ τ)
    (a : ∀ x ∈ A, Setup K T L H R (K^4) G (numerator j P x) τ (1/(K:ℝ)^8))
    (h : ∀ x ∈ A, ∀ w ∈ l, Possible K L H (slope j P T x) (w.win P x))
    (he : endpoint (depth r) * (4*((K*L*H:ℕ):ℝ)/R) ≤ 1)
    (hw : Localized r s U W) (hI : ∀ i ∈ I, i ∉ U)
    (hC : 1 ≤ C) (hf : ∀ i ∈ I, Cost r C (f i))
    (hF : ∀ x ∈ A, unitAE (F x)) (hv : boundedAE v)
    (hv' : Dual.gowersNorm (depth r+d+1) v ^ (2^(depth r+d)) ≤ τ*(τ/64)^(depth r+d))
    (cancel : Cancellation K L H R (K^4) (depth r+d) τ A (slope j P T) F (N*(1/(K:ℝ)^8)))
    (hp : 0 < η)
    (small : (C^b)^(2^(depth r+d)) * (loss (depth r) d * τ) ≤ η^(2^(depth r+d))) :
    ∑ x ∈ A, line P R x s I f W (target j D hv :: l) (F x) ≤ N*R*(2*η) := by
  let ε := Dual.gowersNorm (depth r+d+1) v ^ (2^(depth r+d))
  let Q := fun x => Upper.cuts R τ (windows l P x)
  have es : 0 ≤ ε := by
    rw [show ε = main hd (wordAG v 0) (depth r+d) from (main_word _ _ _ _).symm]
    exact main_nonneg _ _ _
  have mass : (A.card:ℝ) ≤ N := Nat.cast_le.mpr ((card_le_card hA).trans (card_range _).le)
  have main : ∑ _x ∈ A, ε ≤ (N:ℝ)*(512*ε) := by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right mass es).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have edges : ∑ x ∈ A, Q x ≤ (N:ℝ)*(d*(2048*τ*R)) := by
    apply (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => cuts_nonneg _ _ _)).trans
    rw [←hlen]
    exact all_cuts l valid ps hτ tu
  have tp : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have cp := zero_le_one.trans hC
  have gp : 0 < G := Nat.pos_of_mul_pos_left (split ▸ NeZero.pos T : 0 < K^2*G)
  have hM : 4*((K*L*H:ℕ):ℝ)/R ≤ 1 := by rw [mul_div_assoc]; linarith
  have row (x : ℕ) (hx : x ∈ A) :
      RowBound K L T R H (K^4) G (depth r) d τ (1/(K:ℝ)^8) (C ^ I.card) ε (Q x)
        (line P R x s I f W (target j D hv :: l) (F x) / R) (slope j P T x) (F x) :=
    single (f:=f) x (a x hx) hd hM he hw hI cp hf l hl hlen (h x hx) (hF x hx) hv
  have cap := cost I (NeZero.pos K) gp split rp tp (by linarith) kl hr hv' hC small
  have bound := aggregate (r:=fun x => line P R x s I f W (target j D hv :: l) (F x) / R)
    (V:=fun _ => ε) (U:=Q) (α:=slope j P T) hp tp (by positivity : (0:ℝ) ≤ 1/(K:ℝ)^8)
    (by positivity : (0:ℝ) ≤ C ^ I.card) mass (fun _ _ => by unfold line; positivity)
    row main edges cancel cap
  rw [←sum_div,div_le_iff₀ (by positivity)] at bound
  exact bound.trans_eq (by ring)

end Niceness.Audit.Strip

#print axioms Niceness.Audit.Strip.fixed
