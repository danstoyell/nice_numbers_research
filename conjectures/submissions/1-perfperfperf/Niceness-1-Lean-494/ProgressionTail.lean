import ProgressionMode

/-! # Tail intervals of the cyclic order under nonnegative weights -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate Classical
set_option maxRecDepth 4000

variable {R J M G : ℕ} [NeZero M] {X : ℤ} {E : ℝ} {F : ℤ → ℂ} {c : ℂ}

def residue (M : ℕ) [NeZero M] (X : ℤ) (i : ℕ) := (slopeAF M X i).val

theorem slot (rp : 0 < R) (jp : 0 < J) (ep : 0 ≤ E)
    (clean : Clean R J (X/M) E) (hc : ‖c‖ ≤ 1) (j : ℕ) :
    (∑ i ∈ range R, project c F i * weight M J j (residue M X i/(M:ℝ))) ≤
      (∑ i ∈ range R, project c F i) / M + J*(2*R*(E + sumFreq R J (X/M) F))/M := by
  let φ := fun i => residue M X i/(M:ℝ) - j/(M:ℝ)
  have h (d) (dp : 0<d) (du : d<J) :
      ‖∑ i ∈ range R, (project c F i:ℂ)*turnZ (d*φ i)‖ ≤
        2*R*(E + sumFreq R J (X/M) F) := by
    have eq (i : ℕ) : turnZ (d*φ i) = turnZ (d*(X/(M:ℝ)*i)) * turnZ (-(d*(j/(M:ℝ)))) := by
      obtain ⟨p,hp⟩ := mod_phase (M:=M) X i
      unfold φ residue
      rw [hp,mul_add,turn_add,show (d:ℝ)*p=((d*p:ℤ):ℝ) by push_cast;rfl,
        turn_int,mul_one,mul_sub,sub_eq_add_neg,turn_add]
    simp only [eq,← mul_assoc ((project c F _):ℂ),← sum_mul,norm_mul,turn_norm,mul_one]
    exact project_mode (F:=F) rp clean hc dp du
  have mp := NeZero.pos M
  have hn := sumFreq_pos R J (X/M) F
  have ha := (abs_le.mp (doubleAC (project c F) jp φ R (by positivity) h)).2
  have e (i : ℕ) : weight M J j (residue M X i/(M:ℝ)) = fejAB J (φ i)/M := by
    unfold φ
    rw [← evenAC,neg_sub,fejAB,Mid.weight,ray]
    ring
  simp only [e,←mul_div_assoc,←sum_div,←add_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp ha) (by positivity)

def drift (M J G : ℕ) (E : ℝ) : ℝ :=
  2*J*E + 4*(2*G/(M:ℝ)+48*M/(G*(J:ℝ)))

theorem projected (rp : 0 < R) (jp : 0 < J) (jm : J ≤ M) (gp : 0 < G) (ep : 0 ≤ E)
    (clean : Clean R J (X/M) E) (hc : ‖c‖ ≤ 1) (hf : unitAE F)
    {l : ℕ} (hl : l ≤ M) :
    |(∑ i ∈ range R, bitAG (residue M X) l i * project c F i) -
        (1-l/(M:ℝ))*(∑ i ∈ range R, project c F i)| ≤
      R*(drift M J G E + 2*J*sumFreq R J (X/M) F) := by
  have hn := sumFreq_pos R J (X/M) F
  have hu := prefix_boundAG jp jm gp (by positivity) (fun i => (project_bound hc hf i).1)
    (slot rp jp ep clean hc) (fun _ => ZMod.val_lt _) l hl
  have he : prefixAG R (project c F) (residue M X) l +
      (∑ i ∈ range R, bitAG (residue M X) l i * project c F i) = ∑ i ∈ range R, project c F i := by
    rw [prefixAG,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold bitAG
    split_ifs <;> first | omega | simp
  have h4 : ∑ i ∈ range R, project c F i ≤ R*4 := by
    simpa using sum_le_sum (s:=range R) (fun i _ => (project_bound hc hf i).2)
  rw [eq_sub_of_add_eq' he,show ∀ x y t : ℝ, x-y-(1-t)*x= -(y-t*x) by intros;ring,abs_neg]
  apply hu.trans
  unfold slotLossAG drift
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 2*G/(M:ℝ)+48*M/(G*(J:ℝ)) by positivity))).trans_eq (by ring)

end Niceness.Audit.Progression
