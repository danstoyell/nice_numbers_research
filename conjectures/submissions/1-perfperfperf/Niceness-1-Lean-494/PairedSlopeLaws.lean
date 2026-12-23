import PairedSlopeFamily

/-! Passage to the alternatives of the centered progression lemma.
Only modes with nonzero target frequency require a test. -/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 16000

variable {P Q U V j l x S H K W : ℕ} {X : ℝ} {w : ℤ}

def DisjointBlocks (U V K W : ℕ) :=
  (∃ d : ℕ, K ∣ d ∧ V=U*d) ∨ ∃ d : ℕ, W≤d ∧ U=V*d

theorem Target.step (h : Target X P Q U j) (div : (Q:ℤ) ∣ w) (x : ℕ) :
    ∃ n : ℤ, slope j P U 0 x = slope j P U w x + n := by
  obtain ⟨k,rfl⟩ := div
  have qp := h.qp
  have up := h.up
  rw [h.product]
  rcases h.kind with rfl|rfl
  · refine ⟨-2*k,?_⟩
    unfold slope
    norm_num
    field_simp
    ring
  refine ⟨-3*k*(2*x+Q*k),?_⟩
  unfold slope
  norm_num
  field_simp
  ring

theorem Regular.modes (reg : Regular X P Q U V j l w x)
    (sp : 0<S) (sx : (S:ℝ) ≤ X) (enough : 3*X^300*S^20 ≤ H)
    (ex : ℤ → ℤ → Prop)
    (he : ∀ a r : ℤ, j=l → a*U+r*V=0 → ¬Apart X Q w → ex a r) :
    modesAF H S (slope j P U 0 x) (slope l P V w x) ex := by
  have xp : 0<X := lt_of_lt_of_le (by exact_mod_cast sp) sx
  intro a r an au ru neg
  have hb := in_box.mpr ⟨an,integer_size sx au,integer_size sx ru⟩
  have nd : ¬NearInteger (mixed j l P U V w a r x) (2/X^300) :=
    fun z => reg a r hb ⟨z,fun t => neg (he a r t.1 t.2.1 t.2.2)⟩
  exact (direction xp nd H).trans ((le_div_iff₀ (by positivity)).mpr enough)

theorem Regular.alternatives (reg : Regular X P Q U V j l w x)
    (h : Target X P Q U j) (vp : 0<V)
    (sep : j = l → ¬Apart X Q w → (Q:ℤ) ∣ w ∧ DisjointBlocks U V K W)
    (sp : 0<S) (sx : (S:ℝ) ≤ X) (enough : 3*X^300*S^20 ≤ H) :
    alternativesAF H S K W (slope j P U 0 x) (slope l P V w x) := by
  by_cases eq : j=l ∧ ¬Apart X Q w
  · obtain ⟨rfl,ne⟩ := eq
    obtain ⟨div,(⟨d,dk,vd⟩|⟨d,dw,ud⟩)⟩ := sep rfl ne
    · right;left;refine ⟨d,dk,reg.modes sp sx enough _ ?_⟩
      intro a r _ hr _
      have up := h.up
      rw [vd,Nat.cast_mul] at hr
      apply mul_right_cancel₀ (by positivity : (U:ℤ) ≠ 0)
      linear_combination hr
    right;right;refine ⟨d,dw,?_,reg.modes sp sx enough _ ?_⟩
    · obtain ⟨n,en⟩ := h.step div x
      refine ⟨n,?_⟩
      rw [en,ud]
      unfold slope
      rw [Nat.cast_mul]
      ring
    intro a r _ hr _
    rw [ud,Nat.cast_mul] at hr
    apply mul_right_cancel₀ (by positivity : (V:ℤ) ≠ 0)
    linear_combination hr
  left
  exact reg.modes sp sx enough _ (fun _ _ e _ n => eq ⟨e,n⟩)

theorem Regular.target (reg : Regular X P Q U V j l w x)
    (h : Target X P Q U j)
    (sp : 0<S) (sx : (S:ℝ) ≤ X) (enough : 3*X^300*S^20 ≤ H) :
    modesAF H S (slope j P U 0 x) 0 (fun _ _ => False) := by
  intro a r an au _ _
  have hr := reg.modes sp sx enough (fun a r => a*U+r*V=0)
    (fun _ _ _ e _ => e) a 0 an au (Nat.zero_le _) (by
      have up := h.up
      change ¬a*U+0*(V:ℤ)=0
      rw [zero_mul,add_zero]
      exact mul_ne_zero an (show (U:ℤ)≠0 by positivity))
  simpa using hr

theorem Regular.direct (reg : Regular X P Q U V j l w x)
    (h : Target X P Q U j) (d : ℕ) (dp : 0<d) (du : (d:ℝ) ≤ X^10) (R : ℕ) :
    dirAC R (d*slope j P U 0 x) ≤ 3*X^300 := by
  have xp := h.xp
  have up := h.up
  have hb : ((d:ℤ),0) ∈ Box X := by
    apply in_box.mpr
    refine ⟨by positivity,by simpa using du,by simp;positivity⟩
  have nd : ¬NearInteger (mixed j l P U V w d 0 x) (2/X^300) := by
    intro z
    apply reg _ _ hb
    refine ⟨z,?_⟩
    rintro ⟨_,eq,_⟩
    rw [zero_mul,add_zero] at eq
    exact (by positivity : (d:ℤ)*U ≠ 0) eq
  simp only [mixed,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero] at nd
  exact direction xp nd R

end Niceness.Audit.PairedSlope
