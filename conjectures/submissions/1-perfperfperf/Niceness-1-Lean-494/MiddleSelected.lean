import MiddleDirect

/-! Choose a central block, then use a contraction once per e designated positions. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost
open Mid PhaseCode InjectiveSample
open scoped Classical

def order : ℕ := 10000000000000
def parts : ℕ := 100000000000
variable {b L g t e n M T : ℕ} [NeZero b] {P : (Fin b → ℂ) → Prop} {q ε : ℝ}

set_option maxHeartbeats 1800000 in
theorem selected (l : LayoutAI L g t) (f h : WeightsAI b) (big : 256 ≤ b)
    (dy : ∃ u, b=2^u) (hq : 0 < q) (hqu : q ≤ 1)
    (hr : Ready order q P) (C : Finset ℕ) (hC : centralAI L g C)
    (hcap : parts*(e*n+2) ≤ C.card)
    (hh : ∀ i ∈ C, P (restrict h.f (loAI L g+i)))
    (tp : 0 < T) (tu : T ≤ b^t)
    (th : ∀ i ≤ order, T^(40*i) ≤ M^n) (he : (q^e)^40*M ≤ 1)
    (ep : 0 ≤ ε) (eu : ε ≤ 1) (y : 1/((b^(g/2):ℕ):ℝ) ≤ ε^4)
    (cost : ∀ s ≤ order, constantAH s/3 ≤ ε^(4*2^s)*T)
    (Z U F : ℕ → ℂ) (hZ : ∀ i, ‖Z i‖ ≤ 1) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hF : ∀ i, ‖F i‖ ≤ 1) (ξ : ℝ) :
    ‖rawSumAI L g f h Z U F ξ‖ ≤
      2*((b^(g/2):ℕ):ℝ)*(jumpsY (b^L) Z).card + ((b^L:ℕ):ℝ)*(39000*ε) := by
  unfold parts at hcap
  have hn : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj,low,up,dense⟩ := selectAI l C hC hn
  let I := insideAI C (cubeAI L g) t j
  have hlen : lenAI (cubeAI L g) t j ≤ t := min_le_left _ _
  have hd : e*n + 2 ≤ I.card := by unfold I; omega
  have bp := NeZero.pos b
  obtain ⟨yp,yr,yb,nw,wv,room,d1,d2,sp,sr,uq⟩ := scalesAI l big up hlen
  have hm := grid_eqAI l b
  have dw : ∃ u, b^(L-43*g)=2^u := by
    obtain ⟨u,rfl⟩ := dy
    exact ⟨u*(L-43*g),(pow_mul _ _ _).symm⟩
  have hi : I ⊆ range (lenAI (cubeAI L g) t j) := filter_subset _ _
  have good : ∀ i ∈ I, P (restrict (sliceAI h (loAI L g+j*t)) i) := by
    intro i hi
    change P (restrict h.f (loAI L g+j*t+i))
    rw [add_assoc]
    exact hh _ (mem_filter.mp hi).2
  obtain ⟨ne,hr'⟩ := othersAI l j
  have a := (mem_Icc.mp hr').2
  have mem : Sum.inr j ∈ indicesAI L g t := inr_mem_disjSum.mpr hj
  have z := direct yp yr (pow_pos bp _) yb nw wv room dw
    (baseAI l big dy low up) d1 d2 sp sr tp tu (Nat.pow_le_pow_right bp hlen)
    (pairAI l hm f h) mem ne hq hqu hr hr' _ (fun _ x hx => h.cap _ x hx)
    hi good hd (targetAI l hm f h hj rfl low uq) (neighborsAI l hm f h rfl low uq sp tu tp)
    Z U F hZ hU hF ξ ep eu y he (th _ a) (cost _ (by unfold order; omega))
  have gL := (lengthsAI l).2.2
  have eq : gridAI b L g*b^g=b^L := by rw [hm,← pow_add]; congr 1; omega
  unfold gridAI at eq
  rw [raw_eqAI l f h,← Nat.cast_mul,← Nat.cast_mul,eq] at z
  exact z

end Niceness.Audit.Core
