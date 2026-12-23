import PhaseEscape
import PermTokens

noncomputable section
namespace Niceness.Audit.Joint
open Finset

theorem spaced_sub {p : Params} {b : ℕ} (hf : b ∈ powTwoFamily) {u v : Fraction}
    (hu : u ∈ fractions p b) (hv : v ∈ fractions p b)
    (hne : ¬ ∃ i : ℤ, freq u - freq v = i) :
    Spaced b (height p b ^ 2) (freq u - freq v) := by
  obtain ⟨h1,_,hle,hc,_⟩ := fraction_props hf hu
  obtain ⟨h2,_,hle',hc',_⟩ := fraction_props hf hv
  have hp : 0 < u.2 := by omega
  have hp' : 0 < v.2 := by omega
  refine ⟨u.2*v.2,by positivity,by rw [sq]; exact Nat.mul_le_mul hle hle',
    hc.mul_right hc',⟨(u.1:ℤ)*v.2-(v.1:ℤ)*u.2,?_⟩,hne⟩
  unfold freq
  push_cast
  field_simp

theorem spaced_choice {p : Params} {b : ℕ} (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (he : Even b) (hh : b-1 ≤ height p b) {r : FreqPair} (h : r ∈ offDiagonal p b) :
    Spaced b (height p b ^ 2) (freq r.1 - freq r.2) ∨
    Spaced b (height p b ^ 2) (((b:ℝ)-1)*freq r.1) := by
  obtain ⟨ha,hd⟩ := mem_sdiff.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp ha
  by_cases hne : ∃ i : ℤ, freq r.1 - freq r.2 = i
  · right
    obtain ⟨h1,_,hle,hc,_⟩ := fraction_props hf hu
    have hp : 0 < r.1.2 := by omega
    refine ⟨r.1.2,hp,hle.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _),hc,
      ⟨((b:ℤ)-1)*r.1.1,?_⟩,fun hh' => hd (diag_of_coincidence hf hb he hh hu hv hne hh')⟩
    unfold freq
    push_cast
    field_simp
  · exact Or.inl (spaced_sub hf hu hv hne)


theorem block_witness {p : Params} {b n : ℕ} (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (he : Even b) (hh : b-1 ≤ height p b) {r : FreqPair} (h : r ∈ offDiagonal p b)
    {s ℓ : ℕ} (hℓ : height p b ^ 2 ≤ b^ℓ) (hs : s+ℓ+2 ≤ width p b n 2)
    (ht : s+ℓ+2 ≤ width p b n 3) :
    ∃ a c : Positions p b n, (∀ i ∈ ({a,c} : Finset _),
      s ≤ place (p := p) (b := b) (n := n) i ∧ place (p := p) (b := b) (n := n) i < s+ℓ+2) ∧
      ∀ z : ℤ, 1/10 ≤ |Perm.angle p b n r a - Perm.angle p b n r c - z| * b := by
  rcases spaced_choice hf hb he hh h with hx|hx
  · obtain ⟨i,hi,hj,hz⟩ := phase_escape hb hx s ℓ hℓ
    refine ⟨Sum.inl ⟨i,by omega⟩, Sum.inr ⟨i,by omega⟩,?_,?_⟩
    · simp [place,hi,show i < s+ℓ+2 by omega]
    · intro z
      simpa only [Perm.angle,phaseAt,Sum.elim_inr,Sum.elim_inl,sub_mul] using hz z
  · obtain ⟨i,hi,hj,hz⟩ := phase_escape hb hx s ℓ hℓ
    refine ⟨Sum.inl ⟨i+1,by omega⟩,Sum.inl ⟨i,by omega⟩,?_,?_⟩
    · simp [place,hi,show i < s+ℓ+2 by omega,show i+1 < s+ℓ+2 by omega,
        show s ≤ i+1 by omega]
    · intro z
      simp only [Perm.angle,phaseAt,Sum.elim_inl,pow_succ]
      rw [show freq r.1 * ((b:ℝ)^i*b) - freq r.1*b^i =
        ((b:ℝ)-1)*freq r.1*b^i by ring]
      exact hz z

end Niceness.Audit.Joint
