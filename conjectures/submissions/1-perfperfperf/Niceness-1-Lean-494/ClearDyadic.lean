import Tariff
import LargeSieve
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint

variable {p : Params} {b a m k q : ℕ}

def spectrum (p : Params) (b : ℕ) := (fractions p b).image freq

theorem reduced_mem {d i : ℕ} (hd : Odd d) (hi : i < d) (hm : d ≤ height p b) :
    rep d i ∈ fractions p b := by
  have hp : 0 < d := by omega
  have hg := Nat.gcd_dvd_right i d
  have hlt := Nat.div_lt_div_of_lt_of_dvd hg hi
  have hle := (Nat.div_le_self d (Nat.gcd i d)).trans hm
  have ic := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right i hp)
  have io := hd.of_dvd_nat (Nat.div_dvd_of_dvd hg)
  simp only [rep, fractions, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega,by omega⟩,hlt,ic,Nat.odd_iff.mp io⟩

theorem clear_dyadic (hf : b ∈ powTwoFamily) (hq : 0 < q) (hm : q ≤ height p b)
    (hh : height p b ≤ b^a) (r : ℤ) :
    ∃ θ ∈ spectrum p b, ∃ z : ℤ, (r:ℝ)*b^a/q = θ+z := by
  obtain ⟨s,_,_,hs⟩ := hf
  obtain ⟨i,d,ho,hd⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hp : 0 < d := by
    by_contra! h
    rw [show d=0 by omega,mul_zero] at hd; omega
  have hi : 2^i ≤ b^a := (Nat.le_mul_of_pos_right (2^i) hp).trans (hd ▸ hm.trans hh)
  have hdv : 2^i ∣ b^a := by
    rw [hs,← pow_mul] at hi ⊢
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi)
  obtain ⟨u,hu⟩ := hdv
  let w := r * (u:ℤ)
  let j := (w % (d:ℤ)).toNat
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hp
  have hn := Int.emod_nonneg w hd'.ne'
  have hj : j < d := (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos _ hd')
  have hl : d ≤ height p b :=
    (Nat.le_mul_of_pos_left d (by positivity : 0 < 2^i)).trans (hd ▸ hm)
  refine ⟨freq (rep d j), mem_image.mpr ⟨_,reduced_mem ho hj hl,rfl⟩, w/(d:ℤ),?_⟩
  have eq : (j:ℤ)+d*(w/(d:ℤ)) = r*u := by
    rw [show (j:ℤ) = w%(d:ℤ) from Int.toNat_of_nonneg hn,Int.emod_add_mul_ediv]
  have hc : (j:ℝ)+d*↑(w/(d:ℤ)) = (r:ℝ)*u := by exact_mod_cast eq
  rw [freq_rep hp,← Nat.cast_pow, hu,hd]
  push_cast
  field_simp
  linarith

def NearGrid (p : Params) (b U V : ℕ) (x : ℝ) : Prop :=
  ∃ θ ∈ spectrum p b, ∃ z : ℤ, |x-(θ+z)| * V ≤ (height p b:ℝ)/U

theorem small_near (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hh : height p b ≤ b^a)
    (hk : k ∈ smallAL (b^(a+m+a)) (height p b)) :
    NearGrid p b (b^a) (b^m) ((k:ℝ)/(b:ℝ)^(a+m+a)*b^a) := by
  obtain ⟨q,r,hq,hu,hv⟩ := witnessAL hk
  have hq' : 0 < q.toNat := by omega
  obtain ⟨θ,hθ,z,hz⟩ := clear_dyadic hf hq' (by omega : q.toNat ≤ height p b) hh r
  have hcast : (q.toNat:ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q)
  rw [hcast] at hz
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (0:ℝ) < q := by linarith
  have he : |(q:ℝ)*k - r*(b:ℝ)^(a+m+a)| ≤ height p b := by exact_mod_cast hv
  refine ⟨θ,hθ,z,?_⟩
  rw [← hz,Nat.cast_pow,Nat.cast_pow, le_div_iff₀ (by positivity : (0:ℝ) < (b:ℝ)^a),
    ← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^m),
    ← abs_mul]
  apply le_of_mul_le_mul_right _ hq2
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^a), ← abs_mul,
      ← abs_of_pos hq2, ← abs_mul]
  simp only [abs_of_pos hq2, abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^a)]
  have eq : ((k:ℝ)/(b:ℝ)^(a+m+a)*b^a - r*(b:ℝ)^a/q)*b^m*b^a*q =
      (q:ℝ)*k - r*(b:ℝ)^(a+m+a) := by
    rw [pow_add,pow_add]; field_simp
  rw [eq]
  exact he.trans (le_mul_of_one_le_right (by positivity) hq1)

end Niceness.SparseWork
