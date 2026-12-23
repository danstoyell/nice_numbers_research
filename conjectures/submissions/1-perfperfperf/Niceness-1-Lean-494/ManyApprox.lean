import ManyCost

/-! # Cost of polynomial clipping and the uniform binary split -/
noncomputable section
namespace Niceness.Audit.Many
open Energy Finset
open scoped ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ} {f : G → ℂ} {B : ℝ}

theorem Cost.zero : Cost r 0 (0 : G → ℂ) :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,fun j => j.elim,by simp⟩

theorem Cost.pow (hf : Cost r B f) (n : ℕ) : Cost r (B^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact simple_one.cost
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem Cost.scale (hf : Cost r B f) (a : ℝ) : Cost r (|a| *B) (a • f) := by
  obtain ⟨I,_,c,m,hc,hm,he⟩ := hf
  refine ⟨I,inferInstance,fun i => (a:ℂ)*c i,m,?_,hm,?_⟩
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,←mul_sum]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg a)
  intro x
  simp only [Pi.smul_apply, Complex.real_smul, he,mul_sum,mul_assoc]

theorem Cost.conjugate (hf : Cost r B f) : Cost r B (star f) := by
  obtain ⟨I,_,c,m,hc,hm,he⟩ := hf
  refine ⟨I,inferInstance,fun i => conj (c i),fun i => star (m i),?_,
    fun i => (hm i).conjugate,?_⟩
  · simpa
  · intro x
    simp only [Pi.star_apply,Complex.star_def,he,map_sum,map_mul]

theorem radial_bound (p : Polynomial ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ} {f : G → ℂ},
      Cost r B f → Cost r C (fun x => radial p (f x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,hC,hc⟩ := hp
    obtain ⟨D,hD,hd⟩ := hq
    refine ⟨C+D,by positivity,?_⟩
    intro G _ _ r f hf
    convert (hc hf).add (hd hf) using 1
    funext x
    simp [radial,add_smul]
  | monomial n a =>
    refine ⟨|a| *((B*B)^n*B),by positivity,?_⟩
    intro G _ _ r f hf
    convert ((((hf.mul hf.conjugate).pow n).mul hf).scale a) using 1
    funext x
    simp only [radial, Polynomial.eval_monomial, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

theorem iteration_cost (p : Polynomial ℝ) (c : ℝ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {r m : ℕ} {f v : G → ℂ}
      {good : (G → ℂ) → Prop}, m ≤ N → Iteration p c v (Dual.atoms G r) good m f →
        Cost r C f := by
  induction N with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro G _ _ r m f v good hm hi
    rw [Nat.le_zero.mp hm] at hi
    cases hi
    exact Cost.zero.mono zero_le_one
  | succ N ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨C,_,hc⟩ := radial_bound p (B+|c| *1) (by linarith [abs_nonneg c])
    refine ⟨max 1 C,le_max_left _ _,?_⟩
    intro G _ _ r m f v good hm hi
    cases hi with
    | start => exact Cost.zero.mono (zero_le_one.trans (le_max_left _ _))
    | step h _ hψ _ _ =>
      exact (hc ((hb (Nat.le_of_succ_le_succ hm) h).add
        ((simple_atom hψ).cost.scale c))).mono (le_max_right _ _)

theorem half_bound {g : G → ℂ} {j : ℕ} (hj : 2 ≤ j) :
    Dual.gowersNorm j (Dual.half g) ≤ Dual.gowersNorm j g := by
  have jp : 0 < j := by omega
  apply Real.rpow_le_rpow (Dual.cubePower_nonneg jp _) _ (by positivity)
  conv => rhs; rw [Dual.cubePower_scale]
  exact le_mul_of_one_le_left (Dual.cubePower_nonneg jp _) (one_le_pow₀ (by norm_num))

theorem split (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] (v : G → ℂ),
      Bounded v → ∃ w g : G → ℂ, (∀ x, v x = w x + 2*g x) ∧ Bounded w ∧ Bounded g ∧
        Cost r C w ∧ ∀ j, 2 ≤ j → j ≤ r → Dual.gowersNorm j g ≤ δ := by
  obtain ⟨p,hp⟩ := Dual.norm_approximation r hδ
  obtain ⟨C,hC,hc⟩ := iteration_cost p (Dual.threshold r δ) ⌈2 / (Dual.threshold r δ)^2⌉₊
  refine ⟨C,hC,?_⟩
  intro G _ _ v hv
  obtain ⟨w,f,he,hw,hf,hj,_,m,hm,hi⟩ := hp v hv
  refine ⟨w,Dual.half f,?_,hw,?_,hc hm hi,fun j h h' => (half_bound h).trans (hj j h h')⟩
  · intro x
    rw [he,Pi.add_apply,Dual.half]
    ring
  · intro x
    rw [Dual.half,norm_div,Complex.norm_ofNat]
    linarith [hf x]

end Niceness.Audit.Many
