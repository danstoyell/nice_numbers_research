import WeylQuadratic

/-!
# A sharper linear recurrence bound for the upper cube window

The two successive applications below need the density dependence
explicit. Keep the first multiplier linear in the reciprocal density.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open scoped Classical
noncomputable section

variable {K x c ε : ℝ} {L : ℕ} {S : Finset ℕ}

theorem short_gap (hK : 100 ≤ K) (hL : (4*K) ≤ L) (hs : S ⊆ range L)
    (hcard : (L:ℝ) ≤ K*S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ (j:ℝ)-i ≤ (4*K) := by
  have kp : 0 < K := by linarith
  have h2 : 2*K < (4*K) := by nlinarith
  have lp : 0 < (L:ℝ) := by linarith
  let D := range (⌊L/(4*K)⌋₊+1)
  have hd : D.card < S.card := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_left _ kp.le
    apply lt_of_lt_of_le _ hcard
    simp only [D,card_range,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ K * (2 * (L/(4*K))) := by
        apply mul_le_mul_of_nonneg_left _ kp.le
        linarith [Nat.floor_le (show 0 ≤ L/(4*K) by positivity), (one_le_div (by positivity : 0<(4*K))).mpr hL]
      _ < (4*K) * (L/(4*K)) := by
        rw [← mul_assoc,mul_comm K 2]
        exact mul_lt_mul_of_pos_right h2 (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have hm : ∀ i ∈ S, ⌊(i:ℝ)/(4*K)⌋₊ ∈ D := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp (hs hi)).le) (by positivity))))
  have gap {i j : ℕ} (he : ⌊(i:ℝ)/(4*K)⌋₊ = ⌊(j:ℝ)/(4*K)⌋₊) : (j:ℝ)-i ≤ (4*K) := by
    have t := Nat.lt_floor_add_one ((j:ℝ)/(4*K))
    rw [← he] at t
    have e : ((j:ℝ)-i)/(4*K) ≤ 1 := by
      rw [sub_div]
      linarith [Nat.floor_le (show 0 ≤ (i:ℝ)/(4*K) by positivity)]
    exact (div_le_one (by positivity)).mp e
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hd hm
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,hi,j,hj,h,gap he⟩
  · exact ⟨j,hj,i,hi,h,gap he.symm⟩

theorem sharp (hK : 100 ≤ K) (hL : (4*K) ≤ L) (he : 0 ≤ ε) (hε : 128*K^2*ε ≤ 1)
    (hs : S ⊆ range L) (hcard : (L:ℝ) ≤ K*S.card)
    (hit : ∀ i ∈ S, NearInteger (x*i+c) ε) :
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ (4*K) ∧ NearInteger (t*x) (128*K^2*ε/L) := by
  have kp : 0 < K := by linarith
  have lp : 0 < (L:ℝ) := (show 0 < 4*K by positivity).trans_le hL
  obtain ⟨i,hi,j,hj,hij,hg⟩ := short_gap hK hL hs hcard
  let t := j-i
  have ht : (t:ℝ) = (j:ℝ)-i := Nat.cast_sub hij.le
  have th : (t:ℝ) ≤ (4*K) := ht.le.trans hg
  obtain ⟨a,ha⟩ := hit i hi
  obtain ⟨b,hb⟩ := hit j hj
  let u := t*x - ((b-a:ℤ):ℝ)
  let ρ := (4*K)*ε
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
    have f := mul_le_mul th hp (abs_nonneg _) (by positivity)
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
    unfold ρ
    linarith only [hε]
  have r1 : ρ ≤ 1 := by linarith [le_mul_of_one_le_left rp (show 1 ≤ K by linarith)]
  rw [le_div_iff₀ lp,mul_comm |u|]
  have bnd := mul_le_mul_of_nonneg_left (mul_le_mul
    (show 2*L*|u|+2*ρ+2 ≤ 2*L*|u|+4 by linarith)
    (show |u|+2*ρ ≤ 4*ρ by linarith) (by positivity) (by positivity)) kp.le
  have bound := mul_le_mul_of_nonneg_right kr (show 0 ≤ (L:ℝ)*|u| by positivity)
  have target : 32*K*ρ ≤ 128*K^2*ε := by
    unfold ρ
    exact le_of_eq (by ring)
  linarith only [e,bnd,bound,target]

end
end Niceness.Audit.UpperSlope
