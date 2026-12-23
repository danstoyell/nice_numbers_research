import FrequencySum
noncomputable section
namespace Niceness.Audit.Joint
open Finset

theorem reduced_unique {u v : Fraction} (hu : u.1 < u.2) (hv : v.1 < v.2)
    (huc : u.1.Coprime u.2) (hvc : v.1.Coprime v.2) (he : freq u = freq v) : u = v := by
  have hu0 : 0 < u.2 := by omega
  have hv0 : 0 < v.2 := by omega
  have hx : u.1*v.2 = v.1*u.2 := by
    exact_mod_cast (div_eq_div_iff (by positivity : (u.2:ℝ) ≠ 0)
      (by positivity : (v.2:ℝ) ≠ 0)).mp he
  have hd : u.2 = v.2 := Nat.dvd_antisymm
    (huc.symm.dvd_of_dvd_mul_left (by rw [hx]; exact dvd_mul_left _ _))
    (hvc.symm.dvd_of_dvd_mul_left (by rw [← hx]; exact dvd_mul_left _ _))
  rw [hd] at hx
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hv0 hx) hd

theorem fraction_props {p : Params} {b : ℕ} (hf : b ∈ powTwoFamily) {u : Fraction}
    (hu : u ∈ fractions p b) :
    u.1 < u.2 ∧ u.1.Coprime u.2 ∧ u.2 ≤ height p b ∧ b.Coprime u.2 ∧
      0 ≤ freq u ∧ freq u < 1 := by
  simp only [fractions, mem_filter, mem_product, mem_range] at hu
  obtain ⟨k,_,_,hk⟩ := hf
  refine ⟨hu.2.1,hu.2.2.1,Nat.le_of_lt_succ hu.1.2,?_,by unfold freq; positivity,?_⟩
  · rw [hk]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu.2.2.2)).pow_left k
  · have hp : 0 < u.2 := by omega
    exact (div_lt_one (by positivity : (0:ℝ) < u.2)).mpr (by exact_mod_cast hu.2.1)

theorem diag_of_coincidence {p : Params} {b : ℕ} (hf : b ∈ powTwoFamily)
    (hb : 2 ≤ b) (he : Even b) (hh : b-1 ≤ height p b) {u v : Fraction}
    (hu : u ∈ fractions p b) (hv : v ∈ fractions p b)
    (hs : ∃ i : ℤ, freq u - freq v = i)
    (hd : ∃ j : ℤ, ((b:ℝ)-1)*freq u = j) : (u,v) ∈ diagonal b := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := hd
  obtain ⟨hu1,hu2,_,_,hu3,hu4⟩ := fraction_props hf hu
  obtain ⟨hv1,hv2,_,_,hv3,hv4⟩ := fraction_props hf hv
  have hi0 : i = 0 := by
    have h1 : (-1:ℝ) < i := by linarith
    have h2 : (i:ℝ) < 1 := by linarith
    have : (-1:ℤ) < i := by exact_mod_cast h1
    have : i < 1 := by exact_mod_cast h2
    omega
  rw [hi0, Int.cast_zero] at hi
  have huv := reduced_unique hu1 hv1 hu2 hv2 (sub_eq_zero.mp hi)
  have hp : 0 < (b:ℝ)-1 := by
    have : (2:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hj0 : 0 ≤ j := by
    have : (0:ℝ) ≤ j := hj ▸ mul_nonneg hp.le hu3
    exact_mod_cast this
  have hj' : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj0
  have hl : j.toNat < b-1 := by
    have : (j.toNat:ℝ) < (↑(b-1:ℕ):ℝ) := by
      rw [hj', Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, ← hj]
      exact mul_lt_of_lt_one_right hp hu4
    exact_mod_cast this
  have hm := fraction_props hf (rep_mem he hh hl)
  have hrep : rep (b-1) j.toNat = u := by
    apply reduced_unique hm.1 hu1 hm.2.1 hu2
    rw [freq_rep (by omega), hj', Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one,
      div_eq_iff hp.ne', mul_comm, hj]
  exact mem_image.mpr ⟨j.toNat,mem_range.mpr hl,by rw [hrep,huv]⟩

end Niceness.Audit.Joint
