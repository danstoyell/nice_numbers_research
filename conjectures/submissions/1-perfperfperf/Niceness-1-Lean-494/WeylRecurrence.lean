import WeylLinear

/-!
# Quantitative inverse estimate for a linear progression

A positive density of hits within ε of the integers detects the slope
to accuracy O(ε/L), after a bounded multiplication. The start of the
progression is unrestricted. We keep every dependence on density explicit.
-/

namespace Niceness.Audit.Weyl
open Finset JointHeight Niceness.C3
open scoped Classical
noncomputable section

variable {K x c ε : ℝ} {L : ℕ} {S : Finset ℕ}

theorem linear_inverse (hK : 0 < K) (hL : 0 < (L:ℝ))
    (hs : (L:ℝ) ≤ K * ‖∑ i ∈ range L, turnZ (x*i+c)‖) :
    NearInteger x (10*K/L) := by
  by_contra h
  unfold NearInteger at h
  push Not at h
  have t := separated (show 0 < 10*K/L by positivity) (fun p => (h p).le) L c
  have u : K * (5 / (10*K/L)) = (L:ℝ)/2 := by field_simp; ring
  linarith only [hL,u,hs,mul_le_mul_of_nonneg_left t hK.le]

theorem close_pair (hK : 100 ≤ K) (hL : K^2 ≤ L) (hs : S ⊆ range L)
    (hcard : (L:ℝ) ≤ K*S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ (j:ℝ)-i ≤ K^2 := by
  have kp : 0 < K := by linarith
  have h2 : 2*K < K^2 := by nlinarith
  have lp : 0 < (L:ℝ) := by linarith
  let D := range (⌊L/K^2⌋₊+1)
  have hd : D.card < S.card := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_left _ kp.le
    apply lt_of_lt_of_le _ hcard
    simp only [D,card_range,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ K * (2 * (L/K^2)) := by
        apply mul_le_mul_of_nonneg_left _ kp.le
        linarith [Nat.floor_le (show 0 ≤ L/K^2 by positivity), (one_le_div (by positivity : 0<K^2)).mpr hL]
      _ < K^2 * (L/K^2) := by
        rw [← mul_assoc,mul_comm K 2]
        exact mul_lt_mul_of_pos_right h2 (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have hm : ∀ i ∈ S, ⌊(i:ℝ)/K^2⌋₊ ∈ D := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp (hs hi)).le) (by positivity))))
  have gap {i j : ℕ} (he : ⌊(i:ℝ)/K^2⌋₊ = ⌊(j:ℝ)/K^2⌋₊) : (j:ℝ)-i ≤ K^2 := by
    have t := Nat.lt_floor_add_one ((j:ℝ)/K^2)
    rw [← he] at t
    have e : ((j:ℝ)-i)/K^2 ≤ 1 := by
      rw [sub_div]
      linarith [Nat.floor_le (show 0 ≤ (i:ℝ)/K^2 by positivity)]
    exact (div_le_one (by positivity)).mp e
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hd hm
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,hi,j,hj,h,gap he⟩
  · exact ⟨j,hj,i,hi,h,gap he.symm⟩

/-- Cover the range of the affine function by short intervals about integers.
After the first multiplication the slope itself is small. -/
theorem hit_count {u v ρ : ℝ} (hu : 0 < |u|) (hp : 0 ≤ ρ) (hs : S ⊆ range L)
    (hit : ∀ i ∈ S, NearInteger (u*i+v) ρ) :
    (S.card:ℝ) * |u| ≤ (2*L*|u|+2*ρ+2) * (|u|+2*ρ) := by
  let R := (L:ℝ)*|u| + ρ
  have hr : 0 ≤ R := by unfold R; positivity
  let Z := Icc ⌊v-R⌋ ⌊v+R⌋
  let T := fun p : ℤ => S.filter (fun i : ℕ => |u*i+v-p| ≤ ρ)
  have hz : (Z.card:ℝ) ≤ 2*L*|u|+2*ρ+2 := by
    unfold Z
    rw [Int.card_Icc,← Int.cast_natCast, Int.toNat_of_nonneg
      (by have h : ⌊v-R⌋ ≤ ⌊v+R⌋ := Int.floor_mono (by linarith); omega)]
    push_cast
    linarith [Int.floor_le (v+R),Int.lt_floor_add_one (v-R),show R=(L:ℝ)*|u|+ρ from rfl]
  have hT : S ⊆ Z.biUnion T := by
    intro i hi
    obtain ⟨p,hp⟩ := hit i hi
    have hx : |u*(i:ℝ)| ≤ (L:ℝ)*|u| := by
      rw [abs_mul,Nat.abs_cast,mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp (hs hi)).le) hu.le
    have ha : v-R ≤ p ∧ (p:ℝ) ≤ v+R := by
      unfold R
      constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hp).1,(abs_le.mp hp).2]
    refine mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨?_,Int.le_floor.mpr ha.2⟩,mem_filter.mpr ⟨hi,hp⟩⟩
    exact_mod_cast (Int.floor_le _).trans ha.1
  have hc (p : ℤ) : ((T p).card:ℝ) ≤ 1+(2*ρ)/|u| := by
    apply spaced_count _ (fun i : ℕ => |u| * i) hu (by positivity)
    · intro i _ j _ _; exact (mul_sub _ _ _).le
    intro i hi j hj hij
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    rw [← mul_sub,← abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij) : 0 ≤ (j:ℝ)-i),
      ← abs_mul]
    rw [mul_sub,abs_le]
    constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hT).trans card_biUnion_le)
  rw [Nat.cast_sum] at he
  have e := he.trans (sum_le_sum (s:=Z) (fun p _ => hc p))
  rw [sum_const,nsmul_eq_mul] at e
  apply (mul_le_mul_of_nonneg_right e hu.le).trans
  rw [mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hu.ne']
  exact mul_le_mul_of_nonneg_right hz (by positivity)

theorem recurrence (hK : 100 ≤ K) (hL : K^2 ≤ L) (he : 0 ≤ ε) (hε : K^4*ε ≤ 1)
    (hs : S ⊆ range L) (hcard : (L:ℝ) ≤ K*S.card)
    (hit : ∀ i ∈ S, NearInteger (x*i+c) ε) :
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ K^2 ∧ NearInteger (t*x) (K^4*ε/L) := by
  have kp : 0 < K := by linarith
  have lp : 0 < (L:ℝ) := (sq_pos_of_pos kp).trans_le hL
  obtain ⟨i,hi,j,hj,hij,hg⟩ := close_pair hK hL hs hcard
  let t := j-i
  have ht : (t:ℝ) = (j:ℝ)-i := Nat.cast_sub hij.le
  have th : (t:ℝ) ≤ K^2 := ht.le.trans hg
  obtain ⟨a,ha⟩ := hit i hi
  obtain ⟨b,hb⟩ := hit j hj
  let u := t*x - ((b-a:ℤ):ℝ)
  let ρ := K^2*ε
  have rp : 0 ≤ ρ := by unfold ρ; positivity
  have hu : |u| ≤ 2*ρ := by
    have h : ε ≤ ρ := le_mul_of_one_le_left he (by nlinarith)
    unfold u
    rw [ht,Int.cast_sub,abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  refine ⟨t,Nat.sub_pos_of_lt hij,th,b-a,?_⟩
  change |u| ≤ _
  rcases (abs_nonneg u).eq_or_lt with h|h
  · rw [← h]; positivity
  have hit' : ∀ n ∈ S, NearInteger (u*n+t*c) ρ := by
    intro n hn
    obtain ⟨p,hp⟩ := hit n hn
    refine ⟨(t:ℤ)*p-(b-a)*n,?_⟩
    have f := mul_le_mul th hp (abs_nonneg _) (sq_nonneg _)
    rw [← Nat.abs_cast (R:=ℝ) t,← abs_mul] at f
    convert f using 2
    unfold u
    push_cast
    ring
  have e : (L:ℝ)*|u| ≤ K*((2*L*|u|+2*ρ+2)*(|u|+2*ρ)) := by
    apply (mul_le_mul_of_nonneg_right hcard h.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hit_count h rp hs hit') kp.le
  have kr : K*ρ ≤ 1/16 := by
    have f := mul_le_mul_of_nonneg_right (show 16 ≤ K by linarith) (show 0 ≤ K^3*ε by positivity)
    unfold ρ
    linarith
  have r1 : ρ ≤ 1 := by linarith [le_mul_of_one_le_left rp (show 1 ≤ K by linarith)]
  rw [le_div_iff₀ lp,mul_comm |u|]
  have bnd := mul_le_mul_of_nonneg_left (mul_le_mul
    (show 2*L*|u|+2*ρ+2 ≤ 2*L*|u|+4 by linarith)
    (show |u|+2*ρ ≤ 4*ρ by linarith) (by positivity) (by positivity)) kp.le
  have bound := mul_le_mul_of_nonneg_right kr (show 0 ≤ (L:ℝ)*|u| by positivity)
  have target : 32*K*ρ ≤ K^4*ε := by
    unfold ρ
    linarith [mul_le_mul_of_nonneg_right (show 32 ≤ K by linarith) (show 0 ≤ K^3*ε by positivity)]
  linarith only [e,bnd,bound,target]
end
end Niceness.Audit.Weyl
