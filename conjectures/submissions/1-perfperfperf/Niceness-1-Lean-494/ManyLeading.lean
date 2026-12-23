import ManyHits

/-! # A dense set of quadratic hits gives a sharp leading coefficient test -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight

variable {L : ℕ} {K a c d ε : ℝ} {S : Finset ℕ}

theorem near_le {x y z : ℝ} (h : NearInteger x y) (e : y ≤ z) : NearInteger x z := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.trans e⟩

theorem near_sub {x y u v : ℝ} (h : NearInteger x u) (e : NearInteger y v) :
    NearInteger (x-y) (u+v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := e
  refine ⟨p-q,?_⟩
  rw [Int.cast_sub,show x-y-(p-q:ℝ) = (x-p)-(y-q) by ring]
  exact (abs_sub _ _).trans (add_le_add hp hq)

theorem near_scale {x u : ℝ} (m : ℕ) (h : NearInteger x u) :
    NearInteger (m*x) (m*u) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨(m:ℤ)*p,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,←mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem hits_leading (hk : 100 ≤ K) (hl : K^60 ≤ L)
    (he : 0 ≤ ε) (he' : K^60*ε ≤ 1)
    (hs : S ⊆ range L) (hc : (L:ℝ) ≤ K*S.card)
    (hh : ∀ i ∈ S, NearInteger (quadratic a c d i) ε) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^27 ∧ NearInteger (q*a) (K^53*ε/L^2) := by
  have kp : 0 < K := by linarith
  have lp : 0 < (L:ℝ) := by linarith only [hl,bigpower hk (by decide : 1 ≤ 60)]
  obtain ⟨D,hD,hd,ht⟩ := dense_shifts hk lp hs hc
  let P := fun h q : ℕ => NearInteger (q*(2*a)*h+0) (K^13*ε/L)
  have hdetect (h : ℕ) (h₀ : h ∈ D) : ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^6 ∧ P h q := by
    have hg : ∀ n ∈ pairsAt S h, NearInteger (2*a*h*n+(a*h^2+c*h)) (ε+ε) := by
      intro n hn
      obtain ⟨hi,hj⟩ := mem_filter.mp hn
      convert near_sub (hh (n+h) hj) (hh n hi) using 1
      unfold quadratic
      push_cast
      ring
    have err : (K^3)^4*(ε+ε) ≤ 1 := by
      rw [←pow_mul,←two_mul,←mul_assoc,mul_comm _ 2]
      exact (mul_le_mul_of_nonneg_right (absorb hk (by norm_num) (by decide : 3*4<60)) he).trans he'
    obtain ⟨q,hq,hu,hq'⟩ := recurrence (bigpower hk (by decide : 1≤3))
      (by rw [←pow_mul]; exact (grow hk (by decide)).trans hl) (by positivity) err
      ((filter_subset _ _).trans hs) (ht h h₀) hg
    refine ⟨q,hq,by rwa [←pow_mul] at hu,?_⟩
    unfold P
    rw [add_zero,mul_assoc]
    apply near_le hq'
    apply div_le_div_of_nonneg_right _ lp.le
    rw [←pow_mul,←two_mul,←mul_assoc,mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right (absorb hk (by norm_num) (by decide : 3*4<13)) he
  obtain ⟨q,hq,hu,T,hT,hc',hh'⟩ := common hk lp hd P hdetect
  have err : (K^10)^4*(K^13*ε/L) ≤ 1 := by
    rw [←mul_div_assoc,div_le_one lp,←pow_mul,←mul_assoc,←pow_add]
    apply le_trans _ ((grow hk (by decide : 1 ≤ 60)).trans hl)
    exact ((mul_le_mul_of_nonneg_right (grow hk (by decide : 10*4+13≤60)) he).trans he').trans
      (by rw [pow_one]; linarith)
  obtain ⟨t,hp,ht',hh''⟩ := recurrence (bigpower hk (by decide : 1≤10))
    (by rw [←pow_mul]; exact (grow hk (by decide)).trans hl) (by positivity) err (hT.trans hD) hc' hh'
  refine ⟨2*t*q,by positivity,?_,?_⟩
  · push_cast
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul ht' hu (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [←pow_mul,←pow_add]
    exact absorb hk (by norm_num) (by decide)
  · rw [←mul_div_assoc,div_div,←pow_mul,←mul_assoc (K^(10*4)),←pow_add,←sq] at hh''
    convert hh'' using 1
    push_cast
    ring

end Niceness.Audit.Many
