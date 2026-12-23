import PairedLayoutInput
import PairedLayoutGood

/-! The retained rows and the average over the preliminary displacements. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real AuxNiceness.C3.Cost.Mid PairedSlope Many Progression
open scoped Classical ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

variable {b u j a t d c r s G : ℕ} [NeZero b] {f : Family b} {W : ℤ → ℂ}
  {B C D τ η E : ℝ} {T : Finset (Fin b)}

omit [NeZero b] in
theorem mid_cap {m : ℕ} {g : ZMod (b^t) → ℂ} (hg : boundedAE g)
    (l : List (BandAB m)) : unitAE (mid b j a t g l) := by
  intro z
  apply bounded_mulAI (hg _)
  induction l with
  | nil => simp [value]
  | cons k l ih =>
    rw [value,List.map_cons,List.prod_cons]
    exact bounded_mulAI (k.cap _) ih

theorem unit_signal (hf : ∀ i, Contour.Bounded (f i)) (u s : ℕ)
    (hw : unitAE W) {F : ℤ → ℂ} (he : unitAE F) : unitAE (signal u s f W F) := by
  intro z
  exact bounded_mulAI (bounded_mulAI (hw z) (factors_cap hf s _ z)) (he z)

theorem Full.bound {l : List (BandAB (P b (rootLen b) u))}
    (hl : Full b (rootLen b) u j a t l)
    (p : Pick (rootLen b) u j a t) (hb : 1000 ≤ b)
    (hf : ∀ i, Contour.Bounded (f i)) (hw : Localized r s T W)
    (cost : ∀ i ∉ T, Many.upper UpperLayout.radius b s i → Cost r C (f i))
    (g : ZMod (b^t) → ℂ) (hg : boundedAE g)
    (uniform : Dual.gowersNorm (depth r+(4*l.length+2)+2) g ≤ exp (-D*b))
    (z : Budget b u t (Q b (rootLen b) u a t) r G B C D τ η E)
    (cancel : Cancel s u j a t r T f τ) :
    Paired.meanBound (P b (rootLen b) u) (P₀ b (rootLen b) u) (R b u) (R b u^5)
      (Y b u) (signal u s f W (mid b j a t g l)) (exp (-(B+10)*b)^4) := by
  let L := rootLen b
  let N := P b L u
  let M := Q b L u a t
  let I := strip b s L u \ T
  let J := strip b s L u ∩ T
  let n := 4*l.length+2
  have bp : 0<b := by omega
  have rp : 0<R b u := pow_pos bp _
  have yp : 0<Y b u := pow_pos bp _
  have sp := pow_pos rp 5
  have unit := unit_signal hf u s hw.1 (mid_cap (j:=j) (a:=a) hg l)
  have main (d : ℕ) (hd : d ∈ range (R b u^5)) (dp : 0<d)
      (v : ℕ) (hv : v ∈ range (Y b u)) (vl : H b u ≤ v) :
      ∃ A : Finset ℕ, A ⊆ range N ∧ ((range N \ A).card:ℝ) ≤ N*loss b u ∧
        ∑ x ∈ A, Paired.line N (R b u) (P₀ b L u*d) v x
          (signal u s f W (mid b j a t g l)) ≤ N*R b u*(2*η) := by
    let h := P₀ b L u*d
    have dh : M ∣ h := dvd_mul_of_dvd_left (p.vertical b) _
    let w := rows p g hg l h v
    have len : w.length = n := rows_length _ _ _ _ _ _
    have shape := hl.row p hb g hg dh hv vl
    obtain ⟨A,hA,bad,clean⟩ := p.keep hb w (len.le.trans hl.size) shape
    refine ⟨A,hA,bad,?_⟩
    obtain ⟨m,hm⟩ := p.kq b
    obtain ⟨φ,hφ,off⟩ := p.offsets hb hd dp
    have gm : Dual.gowersNorm (depth r+n+2) g ^ (2^(depth r+n+1)) ≤ exp (-D*b) := by
      have dp := z.dp
      have ep : exp (-D*b) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) b])
      exact (pow_le_of_le_one (Upper.norm_pos (by omega) _) (uniform.trans ep) (by positivity)).trans uniform
    have hI (i) (hi : i ∈ I) := (mem_sdiff.mp hi).2
    have inc (i) (hi : i ∈ I) : Cost r C (f i) :=
      cost i (hI i hi) (p.prior (mem_sdiff.mp hi).1)
    have ic : I.card ≤ b := (card_le_univ I).trans_eq (Fintype.card_fin _)
    have ne : w ≠ [] := List.ne_nil_of_length_pos (by rw [len];unfold n;omega)
    have setup (x) (hx : x ∈ A) :
        Setup (b^t) M (b^u) (H b u) (R b u) ((b^t)^4) G (numerator j x) τ E := by
      obtain ⟨D,hD⟩ := List.exists_mem_of_ne_nil w ne
      exact (clean x hx D hD).setup p hb z
    exact Progression.fixed (I:=I) (P:=N) (R:=R b u) (K:=b^t) (M:=M)
      (X:=numerator j) (F:=PairedLayout.sparse s J f N h v)
      (Z:=signal u s f W (mid b j a t g l)) (ζ:=1/((b^t:ℕ):ℝ)^8)
      hA h v hm w ne len (fun D hD => (shape D hD).place)
      rp z.lower z.upper z.ep setup
      (fun x hx D hD => (clean x hx D hD).possible p hb (shape D hD))
      z.cap z.endp hw hI (zero_le_one.trans z.cost) inc
      (fun x _ => sparse_cap hf s J N h v x) hg hφ off gm
      (fun x _ => p.identity (f:=f) g hg l s T W x h v dh)
      (cancel n hl.size d hd dp v hv vl A hA) z.hp (z.small n hl.size I.card ic)
  have e := Progression.outer (P:=N) (R:=R b u) (Q:=P₀ b L u)
    (V:=H b u) (ξ:=loss b u) unit sp yp z.hp.le (by unfold loss;positivity) main
  exact le_trans e (mul_le_mul_of_nonneg_left z.outer (by positivity))

end Niceness.Audit.PairedLayout
