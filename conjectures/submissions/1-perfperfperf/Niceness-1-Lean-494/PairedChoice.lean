import PairedRates
import PairedCancel
import WindowWidth

/-! The number of directions and sparse allowance are chosen before the density and the accuracy. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real Many Progression
open scoped Classical
variable {u d b : ℕ}

abbrev mult (d : ℕ) := 20000000000000000000 * (2*d)

theorem fit (dp : 0<d) (hb : 100000000000000000000*d ≤ b) :
    let u := rootLen b/10000000000000000000
    Scale (rootLen b) u ∧ 0 < u/d ∧ u/d ≤ u ∧ rootLen b ≤ mult d*(u/d) := by
  intro u
  have big : 20000000000000000000 ≤ rootLen b := by unfold rootLen;omega
  have du : d ≤ u := by unfold u rootLen;omega
  have l : Scale (rootLen b) u := at_scale big
  obtain ⟨a,c,e⟩ := WindowRate.width dp du
  refine ⟨l,a,c,l.upper.trans ?_⟩
  rw [mult,mul_assoc]
  exact Nat.mul_le_mul_left _ e

set_option maxHeartbeats 800000 in
theorem paired (r : ℕ) : LocalizedStep (upper UpperLayout.radius) (middle radius) r := by
  obtain ⟨d,hd⟩ := WindowRate.limit (depth r) count
  let c := mult d
  refine ⟨order r,WindowRate.density d c,hd.dp' c,?_⟩
  intro lam B C lp bp hc
  obtain ⟨A,D,rate⟩ := WindowRate.choose (depth r) count bp hc
  have ap : 0<A := lt_of_lt_of_le (by linarith : 0<B+10) rate.grow
  obtain ⟨N,hN⟩ := WindowRate.growth ap c
  refine ⟨lam/(4*c+2),D,by positivity,rate.dp,N+100000000000000000000*d+1000,?_⟩
  intro b hf hb inst s hs f hu S den des T ht cost pkt W hw
  let u := rootLen b/10000000000000000000
  let t := u/d
  have dp := hd.dp
  obtain ⟨l,tp,tu,cap⟩ := fit dp (by omega : 100000000000000000000*d ≤ b)
  have big := hN b (by omega) t tp cap
  have e := UpperLayout.lower_of_exp big
  apply final (τ:=exp (-A*b)) (η:=WindowRate.target (B+10) b)
    (E:=1/((b^t:ℕ):ℝ)^8) l tp tu cap (by omega) hf hs hu den lp des cost pkt hw
  intro j a p
  obtain ⟨G,hG⟩ := numeric p (by omega) hc rate big
  refine ⟨G,hG,cancel p (by omega) (hd.fits u)
    (WindowRate.sparsity hd tp cap T ht) ?_ e hu⟩
  exact fun n hn => (hd.copies n hn).trans (by omega)

end Niceness.Audit.PairedLayout

#print axioms Niceness.Audit.PairedLayout.paired
