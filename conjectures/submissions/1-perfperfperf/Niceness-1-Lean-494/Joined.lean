import OnlyStrips
import StripPieces
import StripFreeze
import ManyCorners
import UpperLayoutCanonical
import ManyStripScale
import UpperNormalize
import UpperLayoutRate
import ManyStripGap
import ManyStripTotal
import StripSingle
import StripFixed
import ManyStripRates
import ManyStripPick
import PairedLayoutPacket
import ManyStripLength
import StripLayoutBands
import StripTarget
import StripSlopeGap

/-! Source: StripTwist -/
/-! # The arbitrary class character belongs to the localized scalar factor -/
noncomputable section
namespace Niceness.Audit.Strip
open Many Joint Finset

variable {b r s : ℕ} {U : Finset (Fin b)} {W : ℤ → ℂ}

def twist (W : ℤ → ℂ) (ξ : ℝ) (n : ℤ) := W n * Niceness.C3.turnZ (ξ*n)

theorem twist_localized (hw : Localized r s U W) (ξ : ℝ) :
    Localized r s U (twist W ξ) := by
  refine ⟨?_,?_,?_⟩
  · intro n
    simpa only [twist,norm_mul,Niceness.C3.turn_norm,mul_one] using hw.1 n
  · intro x h
    obtain ⟨I,hi,c,p,hc,hp,e⟩ := hw.2.1 x h
    let q := fun z : ℤ => ξ*((x+h*z:ℤ):ℝ)
    have v : Vanishes 4 q := by
      simp only [Vanishes]
      intro a b c d i j u v z
      unfold diff q
      push_cast
      ring
    refine ⟨I,hi,c,fun i => p i - (-q),hc,fun i => (hp i).sub v.neg,?_⟩
    intro z
    change W (x+h*z) * wave (q z) = _
    have he : W (x+h*z) = ∑ i, c i * wave (p i z) := e z
    rw [he,sum_mul]
    simp only [Pi.sub_apply,Pi.neg_apply,sub_neg_eq_add,wave_add,mul_assoc]
  · intro i hi
    obtain ⟨c,hc⟩ := hw.2.2 i hi
    refine ⟨c,fun z hz => hc z ?_⟩
    exact fun e => hz (by simp [twist,e])

end Niceness.Audit.Strip
end

/-! Source: StripCanonical -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {b u p s : ℕ} [NeZero b] {f : Family b}

theorem signal_join (s : ℕ) (I U : Finset (Fin b)) (W : ℤ → ℂ)
    (l : List Strip.Block) (n : ℤ) :
    Strip.signal s (I \ U) f W l (factors s (I ∩ U) f) n =
      W n * factors s I f n * Strip.value l n := by
  have e : factors s I f n = factors s (I \ U) f n * factors s (I ∩ U) f n := by
    rw [factors,factors,factors,← prod_union (disjoint_sdiff_inter I U),sdiff_union_inter]
  rw [Strip.signal,e,mul_assoc (W n)]

theorem Scale.identify (l : Scale (rootLen b) u p) (hf : ∀ i, Contour.Bounded (f i))
    (pow : b ∈ powTwoFamily) (hs : (Circle.band b s).Nonempty) (hb : 1000≤b)
    (U : Finset (Fin b)) (W : ℤ → ℂ) (d : List Strip.Block)
    (he : ∀ n : ℕ, Strip.value d n = central hf s (rootLen b) u p n) (ξ : ℝ) :
    (∑ n ∈ range (b^rootLen b), (if len b (n^2)=s then
      W n * Contour.wordProduct f (sample b (word b 2 3 n)) else 0) *
      Weyl.interval b n * Niceness.C3.turnZ (ξ*n)) =
    Strip.raw (b^p) (b^rootLen b)
      (lowAI (Core.weights 0 f hf) (Core.weights s f hf) p)
      (topAI (Core.weights 0 f hf) (Core.weights s f hf) (gap p u) (Core.band_test s))
      (Strip.signal s (region b s (rootLen b) u p \ U) f (Strip.twist W ξ) d
        (factors s (region b s (rootLen b) u p ∩ U) f)) := by
  rw [Strip.raw]
  apply sum_congr rfl
  intro n hn
  let w := Core.weights 0 f hf
  let h := Core.weights s f hf
  let L := rootLen b
  obtain ⟨x,y⟩ := l.limits pow hs
  have a : high L u p 2 = L+gap p u := by norm_num [high,gap];ring
  have c : high L u p 3 = 2*L+gap p u := by norm_num [high,gap];ring
  simp only [signal_join,Strip.twist,Int.cast_natCast,he,central,l.factor_eq hf pow hs,
    topAI,lowAI,part_lowAI,part_rawAI,show AuxNiceness.rootLen b=rootLen b from rfl,
    show AuxNiceness.len = len from rfl,Core.band_test,Weyl.interval]
  by_cases e : len b (n^2)+len b (n^3)=b
  · simp only [e,↓reduceIte,mul_one]
    by_cases g : len b (n^2)=s
    · rw [ite_eq_left g,ite_eq_left g,SparseWork.original_formula (by omega) e (Core.represents f)]
      have low_eq (m : WeightsAI b) (i j : ℕ) : partAI m 0 i (n^j) = rawAI b 0 i j n m := by
        simpa using part_rawAI m 0 i n j
      have we : w.f=Core.extend f := by funext i; simp [w,Core.weights]
      have heq : h.f=SparseWork.skip (Core.extend f) s := rfl
      rw [g,← we]
      rw [show SparseWork.skip w.f s=h.f from by rw [we,heq],← Core.raw_eq w,← Core.raw_eq h,
        low_eq _ _ 2,low_eq _ _ 3]
      have z := l.right
      have ax : high L u p 2 ≤ s := a.trans_le x
      have ay : high L u p 3 ≤ len b (n^3) := c.trans_le (by unfold L;omega)
      rw [raw_split w n 2 _ p (low L u p 2) _ (by norm_num [low])
        (by norm_num [low,high];unfold L;omega) ax,
        raw_split h n 3 _ p (low L u p 3) _ (by norm_num [low];omega)
        (by norm_num [low,high];unfold L;omega) ay,a,c]
      unfold w h L
      ring
    simp [g]
  simp [e]

end Niceness.Audit.StripLayout
end

/-! Source: StripNormalize -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real

variable {b L u p t : ℕ} {B : ℝ}

theorem Scale.small_boundary (l : Scale L u p) (hb : 1000≤b)
    (ht : t≤u) (h : 1/((b^t:ℕ):ℝ) ≤ exp (-(B+20)*b)) {n : ℕ}
    (hn : n ≤ b^(L-(p+4*step u)+2)) :
    2*((b^p:ℕ):ℝ)*R b u*(1+(n:ℝ)) + ((b^L:ℕ):ℝ)*(4*exp (-(B+20)*b)) ≤
      1002*exp (-(B+10)*b)*(b:ℝ)^L := by
  have bp : 0 < b := by omega
  let z := L-(p+4*step u)+2
  have pos : 0 < b^z := by positivity
  have q : 1+(n:ℝ) ≤ 2*((b^z:ℕ):ℝ) := by
    have hn' : n ≤ b^z := hn
    exact_mod_cast (show 1+n ≤ 2*b^z by omega)
  have small : (b^p:ℕ) * R b u * b^z * b^t ≤ b^L := by
    have up := l.up
    have room := l.right
    unfold R
    rw [←pow_add,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right bp
    unfold z step
    unfold step at room
    omega
  have a : ((b^p:ℕ):ℝ) * R b u * ((b^z:ℕ):ℝ) ≤ ((b^L:ℕ):ℝ) * exp (-(B+20)*b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact_mod_cast small
  have e : exp (-(B+20)*b) ≤ exp (-(B+10)*b) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply (add_le_add_left (mul_le_mul_of_nonneg_left q (by positivity))
    (((b^L:ℕ):ℝ)*(4*exp (-(B+20)*b)))).trans
  have v := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (b^L))
  rw [←Nat.cast_pow]
  linarith only [a,v,show 0 ≤ ((b^L:ℕ):ℝ)*exp (-(B+10)*b) by positivity]

end Niceness.Audit.StripLayout
end

/-! Source: StripSimplified -/
/-! # The full raw strip estimate from retained linear rows -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Many
open scoped Classical

variable {b s N R P : ℕ} [NeZero b] {I T : Finset (Fin b)}
  {U Z : ℕ → ℂ} {f : Family b} {W : ℤ → ℂ} {τ η : ℝ} {A : Finset ℕ}

theorem simplified (hf : ∀ i, Contour.Bounded (f i)) (hw : unitAE W)
    (hu : ∀ n, ‖U n‖ ≤ 1) (hz : ∀ n, ‖Z n‖ ≤ 1)
    (l : List Block) (valid : ∀ w ∈ l, w.Valid N P R) (ps : P*R ≤ N)
    (rp : 0 < R) (ht : 1/(R:ℝ) ≤ τ) (tu : τ ≤ 1/256)
    (small : (l.length:ℝ)*(4096*τ) ≤ η) (hA : A ⊆ range N)
    (bad : ((range N \ A).card:ℝ) ≤ N*η)
    (bound : ∑ x ∈ A, line P R x s (I \ T) f W l
      (fun z => factors s (I ∩ T) f (x+P*z)) ≤ N*R*(2*η)) :
    ‖raw P N U Z (signal s (I \ T) f W l (factors s (I ∩ T) f))‖ ≤
      2*P*R*(1+(jumpsY N Z).card) + N*(4*η) := by
  have hc := factors_cap hf s (I ∩ T)
  apply freeze rp hu hz (signal_unit hf hw hc s (I \ T) l)
  apply (mean hf hw hc s (I \ T) l valid ps ht tu hA bad bound).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end Niceness.Audit.Strip

#print axioms Niceness.Audit.Strip.simplified
end

/-! Source: StripWeighted -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {b u p t s r : ℕ} [NeZero b] {f : Family b} {W : ℤ → ℂ} {B τ : ℝ}
    {U : Finset (Fin b)} {S : Finset ℕ}

theorem Scale.weighted_bound (l : Scale (rootLen b) u p) (hf : ∀ i, Contour.Bounded (f i))
    (pow : b ∈ powTwoFamily) (hs : (Circle.band b s).Nonempty) (hb : 1000≤b)
    (hw : Localized r s U W) (d : List Strip.Block)
    (he : ∀ n : ℕ, Strip.value d n = central hf s (rootLen b) u p n)
    (hd : ∀ w ∈ d, w.Valid (b^rootLen b) (b^p) (R b u))
    (tu : t ≤ u) (kl : 1/((b^t:ℕ):ℝ) ≤ τ) (ht : τ ≤ 1/256)
    (le : τ ≤ exp (-(B+20)*b))
    (small : (d.length:ℝ)*(4096*τ) ≤ exp (-(B+20)*b)) (hS : S ⊆ range (b^rootLen b))
    (bad : ((range (b^rootLen b) \ S).card:ℝ) ≤ ((b^rootLen b:ℕ):ℝ)*exp (-(B+20)*b))
    (bound : ∀ ξ : ℝ, ∑ y ∈ S, Strip.line (b^p) (R b u) y s (region b s (rootLen b) u p \ U) f
      (Strip.twist W ξ) d
      (fun z => factors s (region b s (rootLen b) u p ∩ U) f ((y:ℤ)+(b^p:ℕ)*z)) ≤
        ((b^(rootLen b):ℕ):ℝ)*R b u*(2*exp (-(B+20)*b))) :
    ‖Many.weighted s f W‖ ≤ exp (-B*b)*(A b).card := by
  rw [weighted,band,sum_filter]
  apply le_trans _ (UpperLayout.normalize pow hb B)
  apply Weyl.sieve_bound (by omega : 2≤b)
  intro ξ
  rw [l.identify hf pow hs hb U W d he]
  have bp : 0<b := by omega
  have rp : 0<R b u := by unfold R;positivity
  have z := l.right
  have h : gap p u ≤ rootLen b := by unfold gap;omega
  let w := Core.weights 0 f hf
  let k := Core.weights s f hf
  have hz (x y : ℕ) : ‖Core.band_test s x y‖ ≤ 1 := by unfold Core.band_test;split <;> simp
  have hz' (n) : ‖topAI w k (gap p u) (Core.band_test s) n‖ ≤ 1 := by
    simp only [topAI]
    split
    · exact bounded_mulAI (bounded_mulAI (hz _ _) (part_capAI _ _ _ _)) (part_capAI _ _ _ _)
    simp
  have hl' (n) : ‖lowAI w k p n‖ ≤ 1 :=
    bounded_mulAI (part_capAI _ _ _ _) (part_capAI _ _ _ _)
  have ps : b^p * R b u ≤ b^rootLen b := by
    rw [R,← pow_add]
    exact Nat.pow_le_pow_right bp (by omega)
  have hr : 1/(R b u:ℝ) ≤ τ := by
    apply le_trans _ kl
    apply one_div_le_one_div_of_le (by positivity)
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right bp (show t ≤ step u by unfold step;omega))
  apply (Strip.simplified hf (Strip.twist_localized hw ξ).1 hl' hz' d hd ps rp hr ht
    small hS bad (bound ξ)).trans
  exact l.small_boundary hb tu (kl.trans le) (top_jumpsAI _ _ (by omega) h _)

end Niceness.Audit.StripLayout
end

/-! Source: ManyStripCancel -/
/-! # Verifying the sparse cancellation hypothesis in the strip row estimate -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many Progression AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {L u p j a t s b n : ℕ} [NeZero b] {I : Finset (Fin b)} {A : Finset ℕ}
    {f : Family b} {τ : ℝ}

theorem Pick.cancel (w : Pick L u p j a t) (hb : 1000 ≤ b) (hl : L ≤ b)
    (hw : 32*t*charge n ≤ u) (hc : 10*(2^n*I.card) ≤ t)
    (hbig : 2^n ≤ b) (hs : A ⊆ range (b^L))
    (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hI : I ⊆ region b s L u p) (hf : ∀ i, Contour.Bounded (f i)) :
    Cancellation (b^t) (b^u) (H b u) (R b u) ((b^t)^4) n τ A
      ((fun x => (Strip.numerator j (b^p) x : ℝ)/T b a t))
      (fun x z => factors s I f ((x:ℤ)+(b^p:ℕ)*z))
      (((b^L:ℕ):ℝ)*(1/((b^t:ℕ):ℝ)^8)) := by
  have bp : 0<b := by omega
  have tu := w.tu
  have r := w.right
  have l := w.left
  unfold step at r l
  have hr : ((b^t)^32)^charge n ≤ b^u := by
    rw [←pow_mul,←pow_mul,Nat.mul_left_comm t 32,←Nat.mul_assoc 32 t]
    exact Nat.pow_le_pow_right bp hw
  have hz := hr.trans (Nat.le_mul_of_pos_left _ (pow_pos bp t))
  have hh : (b^t)^20 * (b^t*b^u*H b u) ≤ R b u := by
    rw [H,R,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right bp (by unfold step;omega)
  have hx : (b^t)^20 ≤ R b u := by
    rw [R,←pow_mul];exact Nat.pow_le_pow_right bp (by unfold step;omega)
  have hp : R b u^100 ≤ b^p := by
    rw [R,←pow_mul];exact Nat.pow_le_pow_right bp (by unfold step;omega)
  have hD (i) (hi : i ∈ I) (_ : exponent s i = j) :
      (b^p)^2 ≤ b^(place s i)*b := by
    rw [←pow_mul,←pow_succ]
    have := (region_mem (hI hi)).1
    exact Nat.pow_le_pow_right bp (by omega)
  intro qs hlen hd he
  have eq : (fun x => (Strip.numerator j (b^p) x : ℝ)/T b a t) =
      fun x : ℕ => j*(b^p:ℕ)*(x:ℝ)^(j-1)/(T b a t) := by
    funext x
    simp [Strip.numerator]
  rw [eq]
  exact strip_total hb w.tp (by omega) hx
    (hr.trans (Nat.pow_le_pow_right bp (by unfold step;omega)))
    (Nat.pow_le_pow_right bp (by unfold step;omega)) hp (w.start bp) (w.finish bp)
    w.kind hs hlen hz hτ hd hh he (by omega) (hbig.trans (Nat.le_self_pow w.tp.ne' _))
    (fun i hi => w.toScale.place_prior hb (hI hi)) hD (w.gap hb hI) hf

end Niceness.Audit.StripLayout

#print axioms Niceness.Audit.StripLayout.Pick.cancel
end

/-! Source: ManyStripReady -/
/-! # Combining the structured and sparse parts of a strip -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real Many Progression AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {L u p j a t b n r s d G : ℕ} {τ η C D : ℝ}

theorem Pick.square_divisor (z : Pick L u p j a t) (bp : 0<b) :
    ∃ G : ℕ, 0<G ∧ T b a t = (b^t)^2*G := by
  have h := z.lower
  have := z.tu
  unfold step at h
  refine ⟨b^(a-t),by positivity,?_⟩
  rw [T,←pow_add,←pow_mul,←pow_add]
  congr 1
  omega

theorem Pick.tau (z : Pick L u p j a t) (bp : 0<b)
    (kl : 1/((b^t:ℕ):ℝ) ≤ τ) : 1/(R b u:ℝ) ≤ τ := by
  apply le_trans _ kl
  apply one_div_le_one_div_of_le (by positivity)
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right bp (by have := z.tu;unfold step;omega))

theorem Pick.horizon (z : Pick L u p j a t) (bp : 0<b)
    (kl : 1/((b^t:ℕ):ℝ) ≤ τ) : ((b^t*b^u*H b u:ℕ):ℝ)/R b u ≤ τ := by
  apply le_trans _ kl
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show b^t*b^u*H b u*b^t ≤ R b u by
    rw [H,R,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right bp (by have := z.tu;unfold step;omega))

variable [NeZero b] {I : Finset (Fin b)} {S : Finset ℕ} {x : ℝ}
    {W : ℤ → ℂ} {f : Family b} {v : ZMod (b^t) → ℂ}

set_option maxHeartbeats 800000 in
theorem Pick.fixed (z : Pick (rootLen b) u p j a t) (prior : Prior x (rootLen b) u p)
    (hb : 1000 ≤ b) (hs : S ⊆ range (b^(rootLen b)))
    (split : T b a t=(b^t)^2*G)
    (l : List Strip.Block) (ne : l ≠ []) (hl : l.length=d)
    (valid : ∀ w ∈ l, w.Valid (b^(rootLen b)) (b^p) (R b u))
    (kl : 1/((b^t:ℕ):ℝ) ≤ τ) (tu : τ ≤ 1/256)
    (ready : ∀ y ∈ S, Setup (b^t) (T b a t) (b^u) (H b u) (R b u) ((b^t)^4) G
      (Strip.numerator j (b^p) y) τ (1/((b^t:ℕ):ℝ)^8))
    (possible : ∀ y ∈ S, ∀ w ∈ l, Possible (b^t) (b^u) (H b u)
      (Strip.slope j (b^p) (T b a t) y) (w.win (b^p) y))
    (endp : endpoint (depth r)*(4*τ) ≤ 1)
    (hw : Localized r s I W) (hC : 1 ≤ C) (hf : ∀ i, Contour.Bounded (f i))
    (cost : ∀ i ∉ I, middle x b s i → Cost r C (f i))
    (hv : boundedAE v) (norm : Dual.gowersNorm (depth r+d+1) v ≤ exp (-D*b)) (dp : 0<D)
    (eps : exp (-D*b) ≤ τ*(τ/64)^(depth r+d))
    (width : 32*t*charge (depth r+d) ≤ u)
    (copies : 10*(2^(depth r+d)*I.card) ≤ t) (big : 2^(depth r+d) ≤ b)
    (hp : 0 < η)
    (small : (C^b)^(2^(depth r+d)) * (Strip.loss (depth r) d * τ) ≤ η^(2^(depth r+d))) :
    ∑ y ∈ S, Strip.line (b^p) (R b u) y s (region b s (rootLen b) u p \ I) f W
      (Strip.target j (b^a) hv :: l)
      (fun z => factors s (region b s (rootLen b) u p ∩ I) f ((y:ℤ)+(b^p:ℕ)*z)) ≤
        ((b^(rootLen b):ℕ):ℝ)*R b u*(2*η) := by
  let A := region b s (rootLen b) u p
  have bp : 0<b := by omega
  have hq := z.horizon bp kl
  have hcap : ∀ y ∈ S, unitAE (fun z => factors s (A ∩ I) f ((y:ℤ)+(b^p:ℕ)*z)) := by
    intro y _ z
    change ‖factors s (A ∩ I) f ((y:ℤ)+(b^p:ℕ)*z)‖ ≤ 1
    rw [factors,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _)
  have norm' : Dual.gowersNorm (depth r+d+1) v ^ (2^(depth r+d)) ≤ τ*(τ/64)^(depth r+d) := by
    have eu : exp (-D*b) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) b])
    exact (pow_le_of_le_one (Upper.norm_pos (by omega) _) (norm.trans eu) (by positivity)).trans
      (norm.trans eps)
  have hp' : b^p*R b u ≤ b^(rootLen b) :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)).trans (z.toScale.root bp)
  have he : endpoint (depth r)*(4*((b^t*b^u*H b u:ℕ):ℝ)/R b u) ≤ 1 := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by norm_num))
      (endpoint_nonneg _)).trans endp
  have hsp := z.cancel hb (by unfold rootLen;omega) width
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card
      (show A ∩ I ⊆ I from inter_subset_right)))).trans copies)
    big hs kl (show A ∩ I ⊆ A from inter_subset_left) hf
  exact Strip.fixed (K:=b^t) (D:=b^a) (T:=T b a t) (G:=G) (j:=j) (L:=b^u) (H:=H b u) hs rfl split l ne hl valid hp' (pow_pos bp _) (z.tau bp kl) tu kl hq
    ready possible he hw (fun _ hi => (mem_sdiff.mp hi).2) hC
    (fun i hi => cost i (mem_sdiff.mp hi).2 (prior.prior (mem_sdiff.mp hi).1))
    hcap hv norm' hsp hp small

end Niceness.Audit.StripLayout

#print axioms Niceness.Audit.StripLayout.Pick.fixed
end

/-! Source: ManyStripChoice -/
/-! # A packet of prescribed length and positive density inside the linear ranges -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many AuxNiceness.C3.Cost.Mid
open PairedLayout (choose_power places inside)
open scoped Classical

variable {x : ℝ} {u a t s b c : ℕ}

theorem Plan.choose (l : Plan x (rootLen b) u) (tp : 0<t) (tu : t≤u)
    (cap : rootLen b ≤ c*t)
    (C : Finset (Fin b)) (cp : C.Nonempty)
    (hc : ∀ i ∈ C, middle (stripNext x) b s i ∧ ¬middle x b s i) :
    ∃ p j a, Pick (rootLen b) u p j a t ∧ Prior x (rootLen b) u p ∧
      C.card ≤ (4*(2*c)+2)*(inside C s j a t).card := by
  obtain ⟨j,k,h⟩ := choose_power C s
  have pos := card_pos.mpr cp
  have sub : places C s j ⊆ range (3*rootLen b) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have e := (hc i (mem_filter.mp hi).1).2
    rw [middle_iff,not_not] at e
    have := mem_range.mp (mem_filter.mp e).1
    apply mem_range.mpr
    rcases exponent_cases s i with hj|hj <;> rw [hj] at this <;> omega
  obtain ⟨m,_,⟨z,hz⟩,e⟩ := chooseAI tp (places C s j) sub (card_pos.mp (by omega))
  obtain ⟨zl,zh⟩ := mem_filter.mp hz
  rw [mem_range,lenAI] at zl
  obtain ⟨i,hi,eq⟩ := mem_image.mp zh
  obtain ⟨hi,ji⟩ := mem_filter.mp hi
  obtain ⟨p,pick,old⟩ := l.pick tp tu (hc i hi) (a:=m*t) (by omega) (by omega)
  rw [ji] at pick
  have f : (piecesAI (3*rootLen b) t).card ≤ 4*c+1 := by
    rw [piecesAI,card_range,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul tp,
      Nat.succ_mul (4*c+1),add_mul,mul_assoc]
    omega
  have st : insideAI (places C s j) (3*rootLen b) t m ⊆ inside C s j (m*t) t := by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp a).trans_le (min_le_left _ _)),b⟩
  refine ⟨p,j,m*t,pick,old,?_⟩
  have z := e.trans (Nat.mul_le_mul f (card_le_card st))
  rw [show 4*(2*c)+2=2*(4*c+1) by omega,mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ z)

end Niceness.Audit.StripLayout

#print axioms Niceness.Audit.StripLayout.Plan.choose
end

/-! Source: StripLayoutCover -/
/-! Partitioning ordinary intervals at a fixed nuisance width. -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Strip AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 8000
variable {b L u p j a t m d w k r c : ℕ}

abbrev count (c : ℕ) := 5*(3*c+1)
def loss (b u c : ℕ) : ℝ := (count c:ℝ)*(9/((b^(10*u):ℕ):ℝ)^4)

structure Cover (b L u p j a t c : ℕ) (l : List Block) : Prop where
  valid : ∀ z ∈ l, Band b L u p j a t z
  size : l.length ≤ c

theorem Cover.append {l h : List Block} (hl : Cover b L u p j a t c l)
    (hh : Cover b L u p j a t d h) : Cover b L u p j a t (c+d) (l++h) :=
  ⟨fun z hz => (List.mem_append.mp hz).elim (hl.valid z) (hh.valid z),
    by rw [List.length_append];exact Nat.add_le_add hl.size hh.size⟩

theorem value_append (l h : List Block) (n : ℤ) :
    value (l++h) n = value l n * value h n := by simp [value]

variable [NeZero b]

theorem Pick.cover (z : Pick L u p j a t) (hb : 1000 ≤ b) (cap : L ≤ c*u)
    (f : WeightsAI b) (hr : r=2 ∨ r=3) (lin : Linear L u p r m d)
    (sep : j=r → m+d ≤ a ∨ a+t ≤ m) :
    ∃ l, Cover b L u p j a t (3*c+1) l ∧ (0<d → l≠[]) ∧
      ∀ n : ℕ, value l n = rawAI b m d r n f := by
  let e := fun i => chunk f r (m+i*u) (lenAI d u i)
  let I := piecesAI d u
  refine ⟨I.toList.map e,⟨?_,?_⟩,?_,?_⟩
  · intro B h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hu := (pieceAI z.up).mp (Finset.mem_toList.mp hi)
    have l : m ≤ m+i*u := Nat.le_add_right _ _
    have y : m+i*u+lenAI d u i ≤ m+d := by unfold lenAI;omega
    exact z.block hb (e i) (m:=m+i*u) (w:=lenAI d u i) rfl rfl (min_le_left _ _) hr
      (lin.sub l y) (fun e => (sep e).imp (y.trans ·) (·.trans l))
  · have dd : d ≤ 3*L := by
      have := z.right
      rcases hr with rfl|rfl <;> norm_num [Linear,high] at lin <;> omega
    unfold I
    rw [List.length_map,length_toList,piecesAI,card_range,← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul z.up,Nat.succ_mul (3*c+1),add_mul,mul_assoc]
    have := z.up;omega
  · intro dp
    apply List.ne_nil_of_length_pos
    rw [List.length_map,length_toList]
    exact card_pos.mpr ⟨0,(pieceAI z.up).mpr (by simpa using dp)⟩
  intro n
  rw [value,List.map_map,← List.prod_toFinset _ I.nodup_toList,toList_toFinset]
  unfold rawAI
  conv_rhs => rw [← splitAI z.up]
  simp only [e,Function.comp_apply,read,rawAI,add_assoc,I]

end Niceness.Audit.StripLayout

/-! A target in a single interval leaves two ordinary intervals. -/
namespace Niceness.Audit.StripLayout
open Finset Strip AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 8000

variable {b L u p j a t m d w k r c : ℕ} [NeZero b]

theorem Pick.split (z : Pick L u p j a t) (hb : 1000 ≤ b) (cap : L ≤ c*u)
    (f : WeightsAI b) (lin : Linear L u p j m d) (lo : m ≤ a) (hi : a+t ≤ m+d) :
    ∃ l, Cover b L u p j a t (2*(3*c+1)) l ∧
      ∀ n : ℕ, (chunk f j a t).digit n * value l n = rawAI b m d j n f := by
  obtain ⟨l₁,v₁,_,e₁⟩ := z.cover hb cap f z.kind
    (lin.sub le_rfl (by omega : m+(a-m) ≤ m+d)) (fun _ => .inl (by omega))
  obtain ⟨l₂,v₂,_,e₂⟩ := z.cover hb cap f z.kind
    (lin.sub (by omega : m ≤ a+t) (by omega : a+t+(m+d-(a+t)) ≤ m+d)) (fun _ => .inr le_rfl)
  refine ⟨l₁++l₂,by rw [two_mul];exact v₁.append v₂,?_⟩
  intro n
  rw [value_append,e₁,e₂,read]
  conv_rhs =>
    rw [show d=(a-m)+(t+(m+d-(a+t))) by omega,part_joinAI f _ (a-m) _,Nat.add_sub_of_le lo,
      part_joinAI f a t]
  ring

def sides (f : WeightsAI b) (L u p r n : ℕ) :=
  rawAI b p (2*p-p) r n f *
    rawAI b (low L u p r) (high L u p r-low L u p r) r n f

omit [NeZero b] in
theorem Scale.intervals (q : Scale L u p) (hr : r=2 ∨ r=3) :
    Linear L u p r p (2*p-p) ∧
      Linear L u p r (low L u p r) (high L u p r-low L u p r) := by
  have := q.cut hr
  exact ⟨Or.inl ⟨le_rfl,by omega⟩,Or.inr ⟨le_rfl,by omega⟩⟩

theorem Pick.selected (z : Pick L u p j a t) (hb : 1000 ≤ b) (cap : L ≤ c*u)
    (f : WeightsAI b) :
    ∃ l, Cover b L u p j a t (3*(3*c+1)) l ∧
      ∀ n : ℕ, (chunk f j a t).digit n * value l n = sides f L u p j n := by
  obtain ⟨lin₁,lin₂⟩ := z.intervals z.kind
  have sep : 2*p ≤ low L u p j := by unfold low;omega
  have := z.cut z.kind
  rcases z.band with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨l₁,v₁,e₁⟩ := z.split hb cap f lin₁ l (by omega)
    obtain ⟨l₂,v₂,_,e₂⟩ := z.cover hb cap f z.kind lin₂ (fun _ => .inr (by omega))
    refine ⟨l₁++l₂,by rw [show 3*(3*c+1)=2*(3*c+1)+(3*c+1) by omega];exact v₁.append v₂,?_⟩
    intro n
    rw [value_append,← mul_assoc,e₁,e₂];rfl
  obtain ⟨l₁,v₁,e₁⟩ := z.split hb cap f lin₂ l (by omega)
  obtain ⟨l₂,v₂,_,e₂⟩ := z.cover hb cap f z.kind lin₁ (fun _ => .inl (by omega))
  refine ⟨l₁++l₂,by rw [show 3*(3*c+1)=2*(3*c+1)+(3*c+1) by omega];exact v₁.append v₂,?_⟩
  intro n
  rw [value_append,← mul_assoc,e₁,e₂,mul_comm];rfl

theorem Pick.other (z : Pick L u p j a t) (hb : 1000 ≤ b) (cap : L ≤ c*u)
    (f : WeightsAI b) (hr : r=2 ∨ r=3) (ne : j≠r) :
    ∃ l, Cover b L u p j a t (2*(3*c+1)) l ∧ l≠[] ∧
      ∀ n : ℕ, value l n = sides f L u p r n := by
  obtain ⟨lin₁,lin₂⟩ := z.intervals hr
  obtain ⟨l₁,v₁,h,e₁⟩ := z.cover hb cap f hr lin₁ (fun e => (ne e).elim)
  obtain ⟨l₂,v₂,_,e₂⟩ := z.cover hb cap f hr lin₂ (fun e => (ne e).elim)
  refine ⟨l₁++l₂,by rw [two_mul];exact v₁.append v₂,?_,?_⟩
  · have := z.left;have := z.sp
    exact fun e => h (by omega) (List.append_eq_nil_iff.mp e).1
  intro n
  rw [value_append,e₁,e₂];rfl

open Many
variable {f : Family b}

def linear (hf : ∀ i, Contour.Bounded (f i)) (L u p s n : ℕ) :=
  sides (Core.weights 0 f hf) L u p 2 n * sides (Core.weights s f hf) L u p 3 n

/-- Isolate the selected word and partition the other digits into pieces of
width at most u, keeping exact agreement with the four original intervals. -/
theorem Pick.layout (z : Pick L u p j a t) (hb : 1000 ≤ b) (cap : L ≤ c*u)
    (hf : ∀ i, Contour.Bounded (f i)) (s : ℕ) :
    ∃ l, Cover b L u p j a t (count c) l ∧ l≠[] ∧
      ∀ n : ℕ, value (Strip.target j (b^a) (PairedLayout.target_cap hf s j a t)::l) n =
        linear hf L u p s n := by
  have e : count c = 3*(3*c+1)+2*(3*c+1) := by unfold count;omega
  rcases z.kind with rfl|rfl
  · obtain ⟨l,v,h⟩ := z.selected hb cap (Core.weights 0 f hf)
    obtain ⟨l',v',ne,h'⟩ := z.other hb cap (Core.weights s f hf) (Or.inr rfl) (by decide)
    refine ⟨l++l',e.symm ▸ v.append v',fun w => ne (List.append_eq_nil_iff.mp w).2,?_⟩
    intro n
    change (chunk (Core.weights 0 f hf) 2 a t).digit n * value (l++l') n = _
    rw [value_append,← mul_assoc,h,h'];rfl
  obtain ⟨l,v,h⟩ := z.selected hb cap (Core.weights s f hf)
  obtain ⟨l',v',ne,h'⟩ := z.other hb cap (Core.weights 0 f hf) (Or.inl rfl) (by decide)
  refine ⟨l++l',e.symm ▸ v.append v',fun w => ne (List.append_eq_nil_iff.mp w).2,?_⟩
  intro n
  change (chunk (Core.weights s f hf) 3 a t).digit n * value (l++l') n = _
  rw [value_append,← mul_assoc,h,h',mul_comm];rfl

end Niceness.Audit.StripLayout
end

/-! Source: ManyStripAssemble -/
/-! # The full retained-row estimate for selected targets -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real Many Progression AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {u p j a t b r s c k G : ℕ} [NeZero b] {A B C D x lam : ℝ}
    {U V : Finset (Fin b)} {S : Finset ℕ} {f : Family b} {W : ℤ → ℂ}

omit [NeZero b] in
theorem loss_small (hb : 1000 ≤ b) (tu : t≤u)
    (kl : 1/((b^t:ℕ):ℝ) ≤ exp (-A*b))
    (rate : Rates (depth r) (count c) B C A D) :
    loss b u c ≤ exp (-(B+20)*b) := by
  have bp : 0 < b := by omega
  have h : 1/((b^(10*u):ℕ):ℝ)^4 ≤ exp (-A*b) := by
    apply le_trans _ kl
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show b^t ≤ (b^(10*u))^4 by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right bp (by omega))
  apply le_trans _ (rate.outer b bp)
  rw [loss,div_eq_mul_one_div]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (mul_le_mul (by norm_num) h (by positivity) (by norm_num)) (by positivity) (by positivity)

omit [NeZero b] in
theorem edge_small (hb : 1000 ≤ b) {d : ℕ} (hd : d ≤ count c)
    (rate : Rates (depth r) (count c) B C A D) :
    ((d:ℝ)+1)*(4096*exp (-A*b)) ≤ exp (-(B+20)*b) :=
  (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hd) le_rfl)
    (by positivity)).trans (rate.outer b (by omega))

set_option maxHeartbeats 1000000 in
theorem Pick.rows (z : Pick (rootLen b) u p j a t) (prior : Prior x (rootLen b) u p)
    (hb : 1000 ≤ b) (hs : S ⊆ range (b^(rootLen b)))
    (split : T b a t=(b^t)^2*G)
    (l : List Strip.Block) (ne : l ≠ []) (hl : Cover b (rootLen b) u p j a t (count c) l)
    (kl : 1/((b^t:ℕ):ℝ) ≤ exp (-A*b))
    (ready : ∀ y ∈ S, Setup (b^t) (T b a t) (b^u) (H b u) (R b u) ((b^t)^4) G
      (Strip.numerator j (b^p) y) (exp (-A*b)) (1/((b^t:ℕ):ℝ)^8))
    (possible : ∀ y ∈ S, ∀ w ∈ l, Possible (b^t) (b^u) (H b u)
      (Strip.slope j (b^p) (T b a t) y) (w.win (b^p) y))
    (hw : Localized r s U W) (hC : 1 ≤ C) (hf : ∀ i, Contour.Bounded (f i))
    (cost : ∀ i ∉ U, middle x b s i → Cost r C (f i))
    (den : lam*b ≤ V.card)
    (size : V.card ≤ (4*(2*k)+2)*(PairedLayout.inside V s j a t).card)
    (pkt : PacketSmall (depth r+count c+1) (lam/(4*(2*(k:ℝ))+2)) D V f)
    (rate : Rates (depth r) (count c) B C A D)
    (width : ∀ n ≤ count c, 32*t*Many.charge (depth r+n) ≤ u)
    (copies : ∀ n ≤ count c, 40*2^(depth r+n)*U.card ≤ t)
    (big : ∀ n ≤ count c, 2^(depth r+n) ≤ b)
    (ξ : ℝ) :
    ∑ y ∈ S, Strip.line (b^p) (R b u) y s (region b s (rootLen b) u p \ U) f
      (Strip.twist W ξ)
      (Strip.target j (b^a) (PairedLayout.target_cap hf s j a t) :: l)
      (fun z => factors s (region b s (rootLen b) u p ∩ U) f ((y:ℤ)+(b^p:ℕ)*z)) ≤
        ((b^(rootLen b):ℕ):ℝ)*R b u*(2*exp (-(B+20)*b)) := by
  have bp : 1 ≤ b := by omega
  have hlen := hl.size
  have pk : PacketSmall (depth r+count c+1) (lam/(4*((2*k:ℕ):ℝ)+2)) D V f := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using pkt
  have hp := PairedLayout.packet hf size den pk (n:=depth r+l.length+1)
    (by unfold depth;omega) (by omega)
  have hs' : 10*(2^(depth r+l.length)*U.card) ≤ t := by
    have hc := copies _ hlen
    rw [mul_assoc] at hc
    omega
  exact z.fixed prior hb hs split l ne rfl (fun w hw => (hl.valid w hw).valid)
    kl (rate.upper b bp) ready possible (rate.endp _ bp)
    (Strip.twist_localized hw ξ) hC hf cost (PairedLayout.target_cap hf s j a t) hp rate.dp
    (rate.eps b bp _ hlen) (width _ hlen) hs' (big _ hlen) (exp_pos _)
    (rate.small b bp _ hlen)

end Niceness.Audit.StripLayout
#print axioms Niceness.Audit.StripLayout.Pick.rows
end

/-! Source: StripSlopeTest -/
/-! A single large set of roots for the entire linear part. -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Strip StripSlope
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

variable {b L u p j a t c x G : ℕ} {τ : ℝ}

abbrev X (b u : ℕ) := b^(10*u)
abbrev S (b u : ℕ) := (b^u)^2

theorem Pick.test (z : Pick L u p j a t) (hb : 1000 ≤ b) :
    Target (X b u : ℕ) (b^L) (b^p) (T b a t) j := by
  have bp : 0<b := by omega
  have h₁ := z.lower
  have h₂ := z.upper
  have h₃ := z.right
  have up := z.up
  unfold step at h₁ h₂ h₃
  refine ⟨⟨?_,by positivity,?_,?_⟩,z.kind,?_,?_⟩
  · exact_mod_cast hb.trans (Nat.le_self_pow (by omega : 10*u≠0) b)
  · have h : (X b u)^500*b^p ≤ T b a t := by
      rw [X,T,← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right bp (by omega)
    exact_mod_cast h
  · have h : T b a t*(X b u)^500 ≤ (b^L)^(j-1)*b^p := by
      rw [X,T,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,mul_comm L]
      exact Nat.pow_le_pow_right bp (by omega)
    exact_mod_cast h
  · have h : (X b u)^500 ≤ b^L := by
      rw [X,← pow_mul]
      exact Nat.pow_le_pow_right bp (by omega)
    exact_mod_cast h
  rw [T,← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem Scale.enough (z : Scale L u p) (hb : 1000 ≤ b) :
    3*(X b u:ℝ)^300*(S b u:ℝ)^20 ≤ H b u := by
  have bp : 0<b := by omega
  have up := z.up
  suffices 3*(X b u)^300*(S b u)^20 ≤ H b u by exact_mod_cast this
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3≤b))).trans
  rw [X,S,H,←pow_mul,←pow_mul,←pow_mul,←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right bp (by omega)

theorem Pick.clean (z : Pick L u p j a t) (hb : 1000 ≤ b) :
    3*(X b u:ℝ)^300 ≤ R b u*(1/((b^t:ℕ):ℝ)^8) := by
  have bp : 0<b := by omega
  have up := z.up
  have tu := z.tu
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  suffices 3*(X b u)^300*(b^t)^8 ≤ R b u by exact_mod_cast this
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3≤b))).trans
  rw [X,R,step,←pow_mul,←pow_mul,←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right bp (by omega)

def Good (b u p j a t : ℕ) (D : Block) (x : ℕ) :=
  Safe (X b u:ℕ) (S b u) (b^p) (T b a t) D.top j D.degree x

theorem Band.top_pos {D : Block} (h : Band b L u p j a t D) : 0<D.top :=
  Nat.mul_pos h.valid.wp h.valid.place.dp

theorem Good.setup {D : Block} (z : Pick L u p j a t) (hb : 1000 ≤ b)
    (h : Good b u p j a t D x) (gp : 0<G) (tp : 0<τ) (tu : τ≤1) :
    Progression.Setup (b^t) (T b a t) (b^u) (H b u) (R b u) ((b^t)^4) G
      (numerator j (b^p) x) τ (1/((b^t:ℕ):ℝ)^8) := by
  have bp : 0<b := by omega
  have up := z.up
  have ut := z.tu
  have lo := z.lower
  unfold step at lo
  have target := z.test hb
  refine ⟨le_trans (by omega : 256 ≤ b) (Nat.le_self_pow up.ne' _),Nat.pow_le_pow_right bp ut,
    by unfold H;positivity,by unfold R;positivity,by positivity,?_,gp,by positivity,tp,tu,?_,?_⟩
  · rw [T,←pow_mul,←pow_add];exact Nat.pow_le_pow_right bp (by omega)
  · intro d dp du
    refine (Safe.direct h target.tp target.xp d dp ?_ _).trans (z.clean hb)
    have g : d ≤ (S b u)^10 := du.le.trans (by
      rw [S,←pow_mul,←pow_mul,←pow_mul];exact Nat.pow_le_pow_right bp (by omega))
    exact_mod_cast g
  exact Or.inl (Safe.target h target.tp (by positivity) target.xp (z.enough hb))

theorem Good.possible {D : Block} (z : Pick L u p j a t) (hb : 1000 ≤ b)
    (h : Good b u p j a t D x) (v : Band b L u p j a t D) :
    Progression.Possible (b^t) (b^u) (H b u) (beta j (b^p) (T b a t) x) (D.win (b^p) x) := by
  have bp : 0<b := by omega
  have target := z.test hb
  exact ⟨v.valid.wp,v.width,D.beta (b^p) x,rfl,Safe.alternatives h target.tp v.top_pos v.sep
    (by positivity) target.xp (z.enough hb)⟩

set_option maxHeartbeats 2500000 in
/-- Remove a common exceptional set before shifting along the progression.
The cost is per nuisance block and is independent of the target width t. -/
theorem Pick.keep (z : Pick L u p j a t) (hb : 1000 ≤ b) {l : List Block}
    (v : Cover b L u p j a t (count c) l) (ne : l≠[])
    (gp : 0<G) (tp : 0<τ) (tu : τ≤1) :
    ∃ A : Finset ℕ, A ⊆ range (b^L) ∧
      ((range (b^L) \ A).card:ℝ) ≤ ((b^L:ℕ):ℝ)*loss b u c ∧
      (∀ x ∈ A, Progression.Setup (b^t) (T b a t) (b^u) (H b u) (R b u) ((b^t)^4) G
        (numerator j (b^p) x) τ (1/((b^t:ℕ):ℝ)^8)) ∧
      (∀ x ∈ A, ∀ D ∈ l, Progression.Possible (b^t) (b^u) (H b u)
        (beta j (b^p) (T b a t) x) (D.win (b^p) x)) := by
  let A := (range (b^L)).filter fun x => ∀ D ∈ l, Good b u p j a t D x
  obtain ⟨D₀,h₀⟩ := List.exists_mem_of_ne_nil l ne
  refine ⟨A,filter_subset _ _,?_,fun _ hx => Good.setup z hb ((mem_filter.mp hx).2 D₀ h₀) gp tp tu,
    fun _ hx D hd => Good.possible z hb ((mem_filter.mp hx).2 D hd) (v.valid D hd)⟩
  have bp : 0<b := by omega
  have up := z.up
  let bad := fun D => (range (b^L)).filter (fun x => ¬Good b u p j a t D x)
  have e : ((l.toFinset.biUnion bad).card:ℝ)
      ≤ l.toFinset.card*(9*((b^L:ℕ):ℝ)/(X b u:ℝ)^4) := by
      apply (Nat.cast_le.mpr card_biUnion_le).trans
      rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro D hd
      have w := v.valid D (List.mem_toFinset.mp hd)
      refine (z.test hb).bound (S:=S b u) w.valid.place.kind w.top_pos w.nested w.comparable ?_ ?_ ?_
      · have h : 100 ≤ S b u := (by omega : 100≤b).trans (by
          rw [S,←pow_mul];exact Nat.le_self_pow (by omega) _)
        exact_mod_cast h
      · have h : S b u ≤ X b u := by
          rw [S,X,←pow_mul];exact Nat.pow_le_pow_right bp (by omega)
        exact_mod_cast h
      have h : (S b u)^5 = X b u := by rw [S,X,←pow_mul,←pow_mul];congr 1;omega
      exact_mod_cast h
  have sc := l.toFinset_card_le.trans v.size
  have f := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr sc)
    (by positivity : 0 ≤ 9*((b^L:ℕ):ℝ)/(X b u:ℝ)^4)
  apply le_trans _ (e.trans (f.trans_eq (by unfold loss X;ring)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  simp only [A,mem_filter,hx,true_and] at hn
  push Not at hn
  obtain ⟨D,hd,g⟩ := hn
  exact mem_biUnion.mpr ⟨D,List.mem_toFinset.mpr hd,mem_filter.mpr ⟨hx,g⟩⟩

end Niceness.Audit.StripLayout

#print axioms Niceness.Audit.StripLayout.Pick.layout
#print axioms Niceness.Audit.StripLayout.Pick.keep
end

/-! Source: StripFinal -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Real Many Progression Niceness.Audit.Circle
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000

variable {b u p j a t s r c k : ℕ} [NeZero b] {f : Family b} {W : ℤ → ℂ}
  {x B C D E lam : ℝ} {U V : Finset (Fin b)}

theorem Pick.weighted (z : Pick (rootLen b) u p j a t) (prior : Prior x (rootLen b) u p)
    (cap : rootLen b ≤ c*u) (hb : 1000 ≤ b) (pow : b ∈ powTwoFamily)
    (hs : (Circle.band b s).Nonempty)
    (kl : 1/((b^t:ℕ):ℝ) ≤ exp (-E*b))
    (hw : Localized r s U W) (hC : 1 ≤ C) (hf : ∀ i, Contour.Bounded (f i))
    (cost : ∀ i ∉ U, middle x b s i → Cost r C (f i))
    (den : lam*b ≤ V.card)
    (size : V.card ≤ (4*(2*k)+2)*(PairedLayout.inside V s j a t).card)
    (pkt : PacketSmall (depth r+count c+1) (lam/(4*(2*(k:ℝ))+2)) D V f)
    (rate : Rates (depth r) (count c) B C E D)
    (width : ∀ n ≤ count c, 32*t*Many.charge (depth r+n) ≤ u)
    (copies : ∀ n ≤ count c, 40*2^(depth r+n)*U.card ≤ t)
    (big : ∀ n ≤ count c, 2^(depth r+n) ≤ b) :
    ‖Many.weighted s f W‖ ≤ exp (-B*b)*(A b).card := by
  have bp : 0<b := by omega
  obtain ⟨G,gp,split⟩ := z.square_divisor bp
  obtain ⟨l,hl,ne,he⟩ := z.layout hb cap hf s
  have tu := rate.upper b bp
  obtain ⟨S,hS,bad,ready,poss⟩ := z.keep hb hl ne gp (exp_pos (-E*b)) (by linarith)
  have hE : exp (-E*b) ≤ exp (-(B+20)*b) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg rate.grow) (by positivity))
  let target := Strip.target j (b^a) (PairedLayout.target_cap hf s j a t)
  refine z.toScale.weighted_bound hf pow hs hb hw (target::l) he ?_ z.tu kl tu hE ?_ hS ?_
    (z.rows prior hb hS split l ne hl kl ready poss hw hC hf cost den size pkt rate width copies big)
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|m
    · exact z.valid hb rfl rfl rfl
    exact (hl.valid d m).valid
  · simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using edge_small hb hl.size rate
  · exact bad.trans (mul_le_mul_of_nonneg_left (loss_small hb z.tu kl rate) (by positivity))

end Niceness.Audit.StripLayout
#print axioms Niceness.Audit.StripLayout.Pick.weighted
end

/-! Source: Complete -/
/-! # Recover the last two labels for squares and cubes -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many Progression Real
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

theorem strips (x : ℝ) (xp : 0<x) (xt : x<1) (r : ℕ) :
    LocalizedStep (middle x) (middle (stripNext x)) r := by
  obtain ⟨q,qp,choose⟩ := Plan.length xp xt
  let c := 2*q
  obtain ⟨d,hd⟩ := WindowRate.limit (depth r) (count c)
  let k := c*(2*d)
  refine ⟨depth r+count c+1,WindowRate.density d k,hd.dp' k,?_⟩
  intro lam B C lp bp hc
  obtain ⟨E,D,rate⟩ := rates (depth r) (count c) (B:=B) bp hc
  have ep : 0<E := lt_of_lt_of_le (by linarith : 0<B+20) rate.grow
  obtain ⟨N,hN⟩ := WindowRate.growth ep k
  refine ⟨lam/(4*(2*(k:ℝ))+2),D,by positivity,rate.dp,N+5*(d*q+q)+d+1000,?_⟩
  intro b pow hb inst s hs f hf V den des U ht cost pkt W hw
  have dp := hd.dp
  have hi : d*q+q ≤ rootLen b := by unfold rootLen;omega
  let u := rootLen b/q
  let t := u/d
  have du : d ≤ u := (Nat.le_div_iff_mul_le qp).mpr (by omega)
  obtain ⟨l,cap⟩ := choose (rootLen b) (by omega)
  obtain ⟨tp,tu,e⟩ := WindowRate.width dp du
  have bound : rootLen b ≤ k*t := by
    rw [show k*t = c*(2*d*(u/d)) by unfold k t;ring]
    exact cap.trans (Nat.mul_le_mul_left c e)
  have big := hN b (by omega) t tp bound
  have vp : V.Nonempty := by
    apply card_pos.mp
    have bpos : 0 < b := by omega
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0<lam*b) den)
  obtain ⟨p,j,a,z,prior,size⟩ := l.choose tp tu bound V vp des
  exact z.weighted prior cap (by omega) pow hs (UpperLayout.lower_of_exp big) hw hc hf cost den size
    pkt rate (hd.fits u) (WindowRate.sparsity hd tp bound U ht)
    (fun n hn => (hd.copies n hn).trans (by omega))

end Niceness.Audit.StripLayout

namespace Niceness

theorem conjecture_one : Niceness.conj1 :=
  Audit.of_strips Audit.StripLayout.strips

end Niceness

#print Niceness.conj1
#check Niceness.conjecture_one
#print axioms Niceness.conjecture_one
end
