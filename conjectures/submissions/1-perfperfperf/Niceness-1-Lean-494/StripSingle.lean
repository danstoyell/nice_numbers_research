import StripApprox

/-! # A strip row with a single undifferenced target -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Progression Many
open scoped Classical BigOperators

variable {b r s R P K L T D H J G d j : ℕ} [NeZero b] [NeZero K] [NeZero T]
  {I U : Finset (Fin b)} {f : Family b} {W F : ℤ → ℂ}
  {C E τ : ℝ} {v : ZMod K → ℂ}

def line (P R x s : ℕ) (I : Finset (Fin b)) (f : Family b) (W : ℤ → ℂ)
    (l : List Block) (F : ℤ → ℂ) :=
  ‖∑ z ∈ range R, factors s I f (x+P*(z:ℤ)) *
      (W (x+P*(z:ℤ)) * (Upper.nuisance (windows l P x) z * F z))‖

theorem factors_eq (I : Finset (Fin b)) (f : Family b) (x h z : ℤ) :
    ∏ i : I, f i (readDigit b (argument b s x h i) z) = factors s I f (x+h*z) := by
  unfold factors
  conv_rhs => rw [←prod_attach]
  apply prod_congr rfl
  intro i _
  rw [readDigit,arg_eval];rfl

set_option maxHeartbeats 1000000 in
theorem single (x : ℕ) (a : Setup K T L H R J G (numerator j P x) τ E) (hd : T=K*D)
    (hM : 4*((K*L*H:ℕ):ℝ)/R ≤ 1) (he : endpoint (depth r) * (4*((K*L*H:ℕ):ℝ)/R) ≤ 1)
    (hw : Localized r s U W) (hI : ∀ i ∈ I, i ∉ U)
    (hC : 0 ≤ C) (hf : ∀ i ∈ I, Cost r C (f i))
    (l : List Block) (hl : l ≠ []) (hlen : l.length=d)
    (h : ∀ w ∈ l, Possible K L H (numerator j P x/T) (w.win P x))
    (hF : unitAE F) (hv : boundedAE v) :
    RowBound K L T R H J G (depth r) d τ E (C ^ I.card)
      (Dual.gowersNorm (depth r+d+1) v ^ (2^(depth r+d))) (Upper.cuts R τ (windows l P x))
      (line P R x s I f W (target j D hv :: l) F / R) (numerator j P x/T) F := by
  subst d
  let B := fun z : ℤ => W (x+P*z)
  have hmask : Row.Mask (fun _ : Unit => B) (Function.support B) :=
    ⟨fun _ _ => hw.1 _, fun _ z hz => not_not.mp hz⟩
  have hc : ∀ i : I, Cost r C (f i) := fun i => hf _ i.property
  have hwin := hw.window (fun i : I => i.val) (fun i => hI _ i.property)
    (fun _ => (x:ℤ)) (fun _ => (P:ℤ))
    (S:=Function.support B) (fun _ _ hz => hz)
  have hpos : ∀ w ∈ windows l P x, Possible K L H (numerator j P x/T) w := by
    intro w hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    exact h u hu
  have hvar := (word_varAH (M:=T) hv (intercept j D x)).trans
    (show (2:ℝ)*K ≤ 4*K by gcongr;norm_num)
  obtain ⟨ps,hs,hg,hshort,hb⟩ := point a hd hM he (windows l P x)
    (by simpa [windows] using hl) hpos
    (fun i : I => arg_degree s x P i.val) hwin hF (word_capAH hv (intercept j D x))
    hvar (hw.2.1 x P) hmask le_rfl hC hc
  have el : (windows l P x).length = l.length := by simp [windows]
  rw [el] at hs
  refine ⟨ps,hs,hg,hshort,?_⟩
  have eq (z : ℤ) :
      Upper.nuisance (windows l P x) z *
        orbit (slopeAF T (numerator j P x)) F (wordAG v (intercept j D x)) 0 z =
      Upper.nuisance (windows (target j D hv :: l) P x) z * F z := by
    simp only [orbit,add_zero,target_word hd hv,windows,Upper.nuisance,List.map_cons,List.prod_cons]
    ring
  simp only [el,main_word,eq,factors_eq,mul_one,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin,norm_div,Complex.norm_natCast,Fintype.card_coe,bill] at hb
  rw [line,←Fin.sum_univ_eq_sum_range]
  exact hb

end Niceness.Audit.Strip
