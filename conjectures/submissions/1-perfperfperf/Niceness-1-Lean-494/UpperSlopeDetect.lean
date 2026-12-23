import UpperSlopePairs

/-!
# Inverse theorem for crowded quadratic values

Write X for R^(1/1000). A proportion X^(-22) of hits to tolerance
2/X^300 would already force a short denominator detecting the quadratic
term at a scale much finer than 1/T². This avoids any harmonic majorant
and the split between small and large curvature.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open scoped Classical
noncomputable section
set_option maxRecDepth 4000
variable {X a c d : ℝ} {T : ℕ} {S : Finset ℕ}

theorem overlap_slope (hx : 1000 ≤ X) (ht : X^500 ≤ T) (hs : S ⊆ range T)
    (hit : ∀ i ∈ S, NearInteger (quadratic a c d i) (2/X^300))
    (h : ℕ) (hh : (T:ℝ) ≤ X^45*(overlap T S h).card) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X^46 ∧
      NearInteger (q*(2*a*((h:ℝ)-T))) (1/(X^209*T)) := by
  have xb : 100 ≤ X := by linarith
  have xp : 0 < X := by linarith
  let v := (h:ℝ)-T
  have sub : overlap T S h ⊆ range T := (filter_subset _ _).trans hs
  have t (i : ℕ) (hi : i ∈ overlap T S h) :
      NearInteger (2*a*v*i+(a*v^2+c*v)) (4/X^300) := by
    obtain ⟨hi,j,hj,e⟩ := mem_filter.mp hi
    obtain ⟨p,hp⟩ := hit i hi
    obtain ⟨r,hr⟩ := hit j hj
    refine ⟨r-p,?_⟩
    have eq : (j:ℝ) = i+v := by
      have t := congrArg (fun i : ℕ => (i:ℝ)) e
      push_cast at t
      unfold v
      linarith only [t]
    rw [eq] at hr
    unfold quadratic at hp hr
    rw [Int.cast_sub,abs_le]
    constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hr).1,
      (abs_le.mp hr).2, show 4/X^300 = 2/X^300 + 2/X^300 by ring]
  have e : 128*(X^45)^2*(4/X^300) ≤ 1/X^209 := by
    field_simp
    linarith
  have e1 : 1/X^209 ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith only [bigpower xb (by decide : 1 ≤ 209)])
  obtain ⟨q,qp,qu,p,hp⟩ := sharp (bigpower xb (by decide : 1 ≤ 45))
    ((absorb xb (by norm_num : (4:ℝ)≤100) (by decide : 45 < 500)).trans ht)
    (by positivity) (e.trans e1) sub hh t
  refine ⟨q,qp,qu.trans (absorb xb (by norm_num) (by decide)),p,hp.trans ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right e (by positivity)

theorem crowded (hx : 1000 ≤ X) (ht : X^500 ≤ T) (hs : S ⊆ range T)
    (hit : ∀ i ∈ S, NearInteger (quadratic a c d i) (2/X^300))
    (hd : (T:ℝ) ≤ X^22*S.card) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X^140 ∧ NearInteger (q*a) (1/(X^24*T^2)) := by
  have xb : 100 ≤ X := by linarith
  have xp : 0 < X := by linarith
  have t1 : 1 ≤ (T:ℝ) := by linarith only [ht,bigpower xb (by decide : 1 ≤ 500)]
  have tp : 0 < (T:ℝ) := by linarith
  obtain ⟨H,hs',hc,hh⟩ := many_pairs (by positivity) tp hs hd
  have e : 4*(X^22)^2 ≤ X^45 := by
    rw [← pow_mul]
    exact absorb xb (by norm_num) (by decide)
  obtain ⟨q,qp,qu,G,hg,gd,gh⟩ := pigeon xb (by push_cast; positivity)
    (hc.trans (mul_le_mul_of_nonneg_right e (by positivity)))
    (fun h hp => overlap_slope hx ht hs hit h
      ((hh h hp).trans (mul_le_mul_of_nonneg_right e (by positivity))))
  let y := q*(2*a)
  have line (h : ℕ) (hG : h ∈ G) : NearInteger (y*h+ -(y*T)) (1/(X^209*T)) := by
    rw [← sub_eq_add_neg,← mul_sub,mul_assoc]
    exact gh h hG
  have e2 : 128*(X^92)^2*(1/(X^209*T)) ≤ 1/(X^24*T) := by
    field_simp
    linarith
  have e3 : 1/(X^24*T) ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_mul_of_one_le_of_one_le (by linarith only [bigpower xb (by decide : 1≤24)]) t1)
  have room : 4*X^92 ≤ ((2*T:ℕ):ℝ) := by
    push_cast
    linarith only [ht,absorb xb (by norm_num : (4:ℝ) ≤ 100) (by decide : 92 < 500),tp]
  obtain ⟨r,rp,ru,p,hp⟩ := sharp (bigpower xb (by decide : 1 ≤ 92))
    room (by positivity) (e2.trans e3) (hg.trans hs') gd line
  refine ⟨2*r*q,by positivity,?_,p,?_⟩
  · push_cast
    have u := mul_le_mul ru qu (by positivity) (by positivity)
    linarith only [u,absorb xb (by norm_num : (8:ℝ) ≤ 100) (by decide : 138 < 140)]
  push_cast
  rw [show 2*(r:ℝ)*q*a = r*y by unfold y; ring]
  apply (hp.trans (div_le_div_of_nonneg_right e2 (by positivity))).trans
  push_cast
  field_simp
  norm_num

def Bad (X : ℝ) (T : ℕ) (f : ℕ → ℝ) :=
  (range T).filter fun n => NearInteger (f n) (2/X^300)

/-- A single denominator obstruction rules out concentration. -/
theorem sparse (hx : 1000 ≤ X) (ht : X^500 ≤ T) (f : ℕ → ℝ)
    (he : ∀ n, f n = quadratic a c d n)
    (hs : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^140 → ¬ NearInteger (q*a) (1/(X^24*T^2))) :
    ((Bad X T f).card:ℝ) ≤ T/X^22 := by
  have xp : 0 < X := by linarith
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_contra! e
  obtain ⟨q,qp,qu,h⟩ := crowded (S:=Bad X T f) (a:=a) (c:=c) (d:=d) hx ht
    (filter_subset _ _) (fun n hn => by rw [← he]; exact (mem_filter.mp hn).2) e.le
  exact hs q qp qu h

end
end Niceness.Audit.UpperSlope
