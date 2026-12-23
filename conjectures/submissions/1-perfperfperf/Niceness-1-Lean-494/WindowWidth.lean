import ManyScaled

noncomputable section
namespace Niceness.Audit.WindowRate
open Finset Real Many Progression
open scoped Classical

structure Limit (k N d : ℕ) : Prop where
  dp : 0<d
  charge : ∀ n ≤ N, 32*Many.charge (k+n) ≤ d
  copies : ∀ n ≤ N, 2^(k+n) ≤ d

theorem limit (k N : ℕ) : ∃ d, Limit k N d := by
  let f := fun n => 32*charge (k+n) + 2^(k+n)
  obtain ⟨i,_,h⟩ := exists_max_image (range (N+1)) f ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨f i+1,by omega,?_,?_⟩
  · intro n hn
    have z := h n (mem_range.mpr (by omega))
    exact (Nat.le_add_right _ _).trans (z.trans (Nat.le_succ _))
  · intro n hn
    have z := h n (mem_range.mpr (by omega))
    exact (Nat.le_add_left _ _).trans (z.trans (Nat.le_succ _))

variable {d k N u c b t : ℕ}

theorem Limit.fits (h : Limit k N d) (u : ℕ) (n : ℕ) (hn : n ≤ N) :
    32*(u/d)*Many.charge (k+n) ≤ u := by
  rw [show 32*(u/d)*Many.charge (k+n) = (u/d)*(32*Many.charge (k+n)) by ring]
  exact (Nat.mul_le_mul_left _ (h.charge n hn)).trans (Nat.div_mul_le_self _ _)

theorem width (dp : 0 < d) (du : d ≤ u) :
    0 < u/d ∧ u/d ≤ u ∧ u ≤ 2*d*(u/d) := by
  have hp := Nat.div_pos du dp
  have e := Nat.mul_le_mul_left d hp
  have z := Nat.mod_add_div u d
  have m := Nat.mod_lt u dp
  refine ⟨hp,Nat.div_le_self _ _,?_⟩
  rw [mul_assoc]
  omega

def density (d c : ℕ) := 1/(40*(d:ℝ)*(5*c+2))

theorem Limit.dp' (h : Limit k N d) (c : ℕ) : 0 < density d c := by
  have := h.dp
  unfold density
  positivity

theorem sparsity (h : Limit k N d) (tp : 0<t) (hl : rootLen b ≤ c*t)
    (T : Finset (Fin b)) (ht : (T.card:ℝ) ≤ density d c*b) :
    ∀ n ≤ N, 40*2^(k+n)*T.card ≤ t := by
  have dp := h.dp
  have cap : b ≤ (5*c+2)*t := by
    rw [add_mul,mul_assoc];unfold rootLen at hl;omega
  rw [density,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at ht
  have e : T.card*(40*d*(5*c+2)) ≤ b := by exact_mod_cast ht
  intro n hn
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 (h.copies n hn))).trans
  apply Nat.le_of_mul_le_mul_left _ (show 0<5*c+2 by omega)
  exact (le_of_eq (show (5*c+2)*(40*d*T.card)=T.card*(40*d*(5*c+2)) by ring)).trans (e.trans cap)

theorem growth {A : ℝ} (ap : 0 < A) (c : ℕ) :
    ∃ M : ℕ, ∀ b ≥ M, ∀ t, 0<t → rootLen b ≤ c*t → exp (A*b) ≤ ((b^t:ℕ):ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (A*(5*c+2)))
  refine ⟨M,?_⟩
  intro b hb t tp hl
  have e : exp (A*(5*c+2)) ≤ (b:ℝ) := hM.le.trans (Nat.cast_le.mpr hb)
  have a : b ≤ (5*c+2)*t := by rw [add_mul,mul_assoc];unfold rootLen at hl;omega
  rw [Nat.cast_pow]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le e t)
  rw [← exp_nat_mul,exp_le_exp]
  have h : (b:ℝ) ≤ (5*c+2)*t := by exact_mod_cast a
  exact (mul_le_mul_of_nonneg_left h ap.le).trans_eq (by ring)

end Niceness.Audit.WindowRate
