import SparseCut
import ChooseBlocks
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint

def rate : ℝ := 100000001
def density (p : Params) := p.η/(32*depth)
theorem depth_pos : 0 < depth := by decide
theorem density_pos {p : Params} (h : 0 < p.η) : 0 < density p := by
  have := depth_pos
  unfold density; positivity

variable {p : Params} {b ℓ : ℕ}

theorem height_min (hc : p.C₀ = rate) (hb : 2 ≤ b) :
    exp (100000000*b) ≤ (height p b:ℝ) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : 1 ≤ exp (100000000*b) := one_le_exp (by positivity)
  have h2 : 2 ≤ exp (b:ℝ) := by linarith [add_one_le_exp (b:ℝ)]
  have ht : exp (p.C₀*b) < (height p b:ℝ)+1 := Nat.lt_floor_add_one _
  rw [hc,rate,show (100000001:ℝ) * b = 100000000*b + b by ring,exp_add] at ht
  nlinarith

theorem height_max (hc : p.C₀ = rate) (hb : 2 ≤ b)
    (hl : 4*(10*rate+1)*b ≤ ℓ*log (b:ℝ)) : height p b ^ 40 ≤ b^ℓ := by
  have hb' : (0:ℝ) < b := by positivity
  have h : (height p b:ℝ) ≤ exp (p.C₀*b) := Nat.floor_le (exp_pos _).le
  have hw : (height p b:ℝ)^40 ≤ (b:ℝ)^ℓ := by
    apply (pow_le_pow_left₀ (by positivity) h 40).trans
    rw [← exp_nat_mul,← exp_log (pow_pos hb' ℓ),log_pow,exp_le_exp,hc]
    push_cast
    linarith
  exact_mod_cast hw

theorem choose_length (hc : p.C₀ = rate) (h0 : 0 < p.η) :
    ∃ N : ℕ, ∀ b ≥ N, ∃ ℓ : ℕ, (ℓ:ℝ) ≤ p.η/20*b ∧
      height p b ^ 40 ≤ b^ℓ ∧ (height p b+1)^4 ≤ b^ℓ := by
  obtain ⟨_,_,_,h⟩ := Perm.choose_blocks (10*rate) (by norm_num [rate])
  obtain ⟨N,hN⟩ := h (p.η/20) (by positivity)
  refine ⟨N+2,?_⟩
  intro b hb
  obtain ⟨J,ℓ,_,_,hs,hl,_⟩ := hN b (by omega)
  have hc1 : 1 ≤ p.C₀ := by rw [hc];norm_num [rate]
  refine ⟨ℓ,hs,height_max hc (by omega) hl,Perm.sufficient_length (by omega) hc1 ?_⟩
  rw [hc]
  have hh : 4*(rate+1) ≤ 4*(10*rate+1) := by norm_num [rate]
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg b)).trans hl

theorem choose_guard (h0 : 0 < p.η) (hη : p.η ≤ 1/20)
    (hb : 100 ≤ b) (hsize : 10 ≤ p.η*b)
    (hl : (ℓ:ℝ) ≤ p.η/20*b) {I J : Finset ℕ}
    (hi : (I.card:ℝ) ≤ density p*b) (hj : (J.card:ℝ) ≤ density p*b) :
    2*ℓ ≤ guard p b ∧ 5*guard p b ≤ rootLen b ∧
    2*(depth*I.card)+2*(depth*J.card) < guard p b / 2 + 1 := by
  have hl' : (b:ℝ) ≤ 5*(rootLen b:ℝ)+1 := by
    exact_mod_cast (by unfold rootLen; omega : b ≤ 5*rootLen b+1)
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hd : ((guard p b):ℝ) ≤ 3*p.η*rootLen b := Nat.floor_le (by positivity)
  have hg : 3*p.η*rootLen b < ((guard p b):ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : p.η*b/3 ≤ ((guard p b):ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hl' h0.le]
  have high : 5*((guard p b):ℝ) ≤ rootLen b := by
    linarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) (rootLen b)),
      Nat.cast_nonneg (α := ℝ) (rootLen b)]
  have dp : (0:ℝ) < depth := by exact_mod_cast depth_pos
  have bound {K : Finset ℕ} (h : (K.card:ℝ) ≤ density p*b) :
      32*(depth:ℝ)*K.card ≤ p.η*b := by
    rw [density,div_mul_eq_mul_div] at h
    linarith [(le_div_iff₀ (by positivity : 0 < 32*(depth:ℝ))).mp h]
  have ht : 2*(2*(depth*I.card)+2*(depth*J.card)) ≤ guard p b := by
    exact_mod_cast (show (2:ℝ)*(2*((depth:ℝ)*I.card)+2*((depth:ℝ)*J.card)) ≤ guard p b by
      linarith [bound hi,bound hj])
  refine ⟨?_,by exact_mod_cast high,by omega⟩
  exact_mod_cast (show (2:ℝ)*ℓ ≤ guard p b by linarith)

end Niceness.SparseWork
