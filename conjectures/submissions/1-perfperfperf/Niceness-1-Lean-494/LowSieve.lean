import LowShift

/-!
# Uniform size of the integer sieve

We place an entire progression of b^(L-2) roots inside each legal band.
This makes the translation error small even after normalization by the
independent probability of a matching exterior.
-/
noncomputable section
namespace Niceness.Audit.Low
open Finset
variable {b : ℕ}

private theorem band_len {n l e u lo hi : ℕ} (hb : 2 ≤ b) (he : 0 < e)
    (hlo : lo*b^l ≤ n) (hhi : n < hi*b^l)
    (h₁ : b^u ≤ lo^e) (h₂ : hi^e ≤ b^(u+1)) :
    len b (n^e) = u+l*e+1 := by
  have hp : b^(u+l*e) ≤ n^e := by
    rw [pow_add,pow_mul]
    exact ((Nat.mul_le_mul_right _ h₁).trans_eq (mul_pow _ _ _).symm).trans
      (Nat.pow_le_pow_left hlo _)
  have hq : n^e < b^(u+l*e+1) := by
    rw [show u+l*e+1=u+1+l*e by omega,pow_add,pow_mul]
    apply (Nat.pow_lt_pow_left hhi he.ne').trans_le
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ h₂
  have h : 0 < n^e := lt_of_lt_of_le (by positivity) hp
  rw [len_eq_log hb h.ne',Nat.log_eq_of_pow_le_of_lt_pow hp hq]

private theorem band_count {l u v a lo hi : ℕ} (hb : 2 ≤ b) (he : Even b)
    (hlen : b = 5*l+u+v+2)
    (hl : lo ≤ (b-1)*a) (hh : (b-1)*(a+1) ≤ hi)
    (hs : b^u ≤ lo^2) (hs' : hi^2 ≤ b^(u+1)) (hc : b^v ≤ lo^3) (hc' : hi^3 ≤ b^(v+1)) :
    b^l ≤ (A b).card := by
  let f := fun x => (b-1)*(a*b^l+x)
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b-1) h)
  have hsub : (range (b^l)).image f ⊆ A b := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have hlo : lo*b^l ≤ f x := by
      apply (Nat.mul_le_mul_right _ hl).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hhi : f x < hi*b^l := by
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hh)
      rw [mul_assoc,add_mul,one_mul]
      exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (mem_range.mp hx) _) (by omega)
    rw [mem_sieveRoots hb (by decide)]
    constructor
    · rw [band_len hb (by decide : 0 < 2) hlo hhi hs hs',
        band_len hb (by decide : 0 < 3) hlo hhi hc hc']
      omega
    · have hd : b-1 ∣ f x := dvd_mul_right _ _
      have hz : Nat.ModEq (b-1) (f x ^ 2 + f x ^ 3) 0 :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_pow hd (by decide)) (dvd_pow hd (by decide)))
      refine hz.trans (Nat.ModEq.symm (Nat.modEq_zero_iff_dvd.mpr ?_))
      have he' : b = 2 * (b / 2) := by obtain ⟨k,hk⟩ := he; omega
      have H : b*(b-1)/2 = (b/2)*(b-1) := by
        conv_lhs => lhs; lhs; rw [he']
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [H]
      exact dvd_mul_left _ _
  simpa only [card_image_of_injective _ hinj,card_range] using card_le_card hsub

private theorem band_two (hb : 512 ≤ b) (he : Even b) (hm : b%5 = 2) :
    b^(rootLen b - 2) ≤ (A b).card := by
  apply band_count (u := 2) (v := 3) (lo := b) (hi := 3*b) (a := 2)
    (by omega) he (by unfold rootLen; omega) (by omega) (by omega) le_rfl _ le_rfl
  · rw [mul_pow,pow_succ' b 3]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [mul_pow,pow_succ' b 2]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem band_three {c : ℕ} (hb : 512 ≤ b) (he : Even b)
    (hm : b%5 = 3) (hbc : b = 2*c^2) :
    b^(rootLen b - 2) ≤ (A b).card := by
  have hc : 16 ≤ c := by
    by_contra! h
    have := Nat.pow_le_pow_left (show c ≤ 15 by omega) 2
    omega
  have hcl : c^3 ≤ (b-1)*(c-1) := by
    rw [Nat.mul_sub_one,Nat.sub_mul,one_mul]
    have h : 2*c^2+c ≤ c^3 := by
      nlinarith [Nat.mul_le_mul_right (c^2) hc]
    have : b*c = 2*c^3 := by rw [hbc]; ring
    omega
  have hch : (b-1)*(c-1+1) ≤ b*c := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hcb : b ≤ c^3 := by
    rw [hbc,pow_succ' c 2]
    exact Nat.mul_le_mul_right _ (by omega)
  apply band_count (u := 2) (v := 4) (lo := c^3) (hi := b*c) (a := c-1)
    (by omega) he (by unfold rootLen; omega) hcl hch (Nat.pow_le_pow_left hcb _)
  · rw [mul_pow,pow_succ b 2]
    exact Nat.mul_le_mul_left _ (by omega)
  · calc
      b^4 = 16*c^8 := by rw [hbc]; ring
      _ ≤ c*c^8 := Nat.mul_le_mul_right _ hc
      _ = (c^3)^3 := by ring
  · have h : c^3 ≤ b^2 := by
      rw [hbc,mul_pow,← pow_mul]
      exact (Nat.pow_le_pow_right (by omega : 0 < c) (by decide : 3 ≤ 2*2)).trans
        (Nat.le_mul_of_pos_left _ (by decide))
    rw [mul_pow,show 4+1 = 3+2 from rfl,pow_add b 3 2]
    exact Nat.mul_le_mul_left _ h

/-- The size bound holds in each residue of the dyadic exponent allowed
by the problem, extending the square-base bound in Sieve. -/
theorem full_sieve (hf : b ∈ powTwoFamily) (hb : 512 ≤ b) :
    b^(rootLen b - 2) ≤ (A b).card := by
  obtain ⟨k,hk,hnd,hpow⟩ := hf
  have he : Even b := by rw [hpow]; exact even_two.pow_of_ne_zero (by omega)
  have hm : b % 5 = 2^(k % 4) % 5 := by
    rw [hpow]
    calc
      _ = 2^(4*(k/4)+k%4)%5 := by rw [show 4*(k/4)+k%4 = k by omega]
      _ = _ := by rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  let c := 2^(k/2)
  have hc : c^2 = 2^(2*(k/2)) := by unfold c; rw [← pow_mul,mul_comm]
  rcases show k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 by omega with h|h|h
  · exact band_two hb he (by rw [hm,h]; decide)
  · have hbc : b = c^2 := by rw [hpow,hc,show 2*(k/2) = k by omega]
    have hc' : 9 ≤ c := by
      by_contra! h'
      have := Nat.pow_le_pow_left (show c ≤ 8 by omega) 2
      omega
    have hm' : b%5 = 4 := by rw [hm,h]; decide
    exact sieve_lower hc' hbc (by unfold rootLen; omega) he
  · have hbc : b = 2*c^2 := by rw [hpow,hc,← pow_succ',show 2*(k/2)+1=k by omega]
    exact band_three hb he (by rw [hm,h]; decide) hbc

theorem guard_room {p : Joint.Params} (h₀ : 0 ≤ p.η) (h₁ : p.η ≤ 1/20)
    (hb : 512 ≤ b) :
    8 * Joint.guard p b ≤ b ∧ 4*Joint.guard p b + 4 ≤ rootLen b-2 := by
  have h : ((Joint.guard p b):ℝ) ≤ 3*p.η*(rootLen b:ℝ) := Nat.floor_le (by positivity)
  have h' : 20 * ((Joint.guard p b):ℝ) ≤ 3*rootLen b := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (rootLen b))]
  have h'' : 20 * Joint.guard p b ≤ 3 * rootLen b := by exact_mod_cast h'
  unfold rootLen at *
  omega

/-- The independence error is below 1/100 of the predicted total, after
normalization on the exponentially small scale of the target. -/
theorem decouple_relative {p : Joint.Params} (h₀ : 0 ≤ p.η) (h₁ : p.η ≤ 1/20)
    (hf : b ∈ powTwoFamily) (hb : 512 ≤ b) (t : Joint.Target b) :
    |(∑ n ∈ A b, Joint.assignments p b n t) -
      independent (Joint.inventory b t) (Joint.guard p b) (Joint.guard p b)| ≤
        Joint.expectedInjections b (Joint.exteriorSize p b) / 100 := by
  let g := Joint.guard p b
  have hd := decouple p (by omega : 2 ≤ b) (fun _ hn => Joint.has_room h₀ h₁ hf hn) t
  obtain ⟨hr,hl⟩ := guard_room h₀ h₁ hb
  have hsc : 4*b*b^(3*g)*100*2^(4*g) ≤ (A b).card := by
    apply le_trans _ (full_sieve hf hb)
    have hp : 2^(4*g) ≤ b^g := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ 4*b*b^(3*g)*100*b^g := Nat.mul_le_mul_left _ hp
      _ = 400*b*b^(4*g) := by rw [show 4*g = 3*g+g by omega,pow_add]; ring
      _ ≤ b*b*b^(4*g) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = b^(2+4*g) := by rw [pow_add,pow_two]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold g; omega)
  have hs : 4*(b:ℝ)*b^(3*g)*100*2^(4*g) ≤ (A b).card := by exact_mod_cast hsc
  have hm := Exterior.mass_half (s := b) (n := 4*g) (by omega : 0 < b)
    (by unfold g; omega)
  refine hd.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 100)).mpr ?_)
  change 4*(b:ℝ)*b^(3*g)*100 ≤ (A b).card * Exterior.mass b b (4*g)
  apply le_trans _ (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ Exterior.mass b b (4*g) by unfold Exterior.mass; positivity))
  rw [mul_assoc _ (2^(4*g):ℝ)]
  exact le_mul_of_one_le_right (by positivity) hm

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.decouple_relative
