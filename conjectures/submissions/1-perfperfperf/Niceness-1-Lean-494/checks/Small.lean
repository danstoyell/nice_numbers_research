import NicenessConjectures.Lemmas
namespace Niceness.Audit

-- A finite boundary check with the original definitions.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem eight :
    Q 8 2 3 0 = 0 ∧ Q 8 2 3 1 = 1 := by
  decide +kernel

theorem necessary_cutoff {B : ℕ}
    (h : ∀ b ∈ powTwoFamily, B ≤ b → Q b 2 3 1 ≤ b / 2 * (b / 2 - 1) * Q b 2 3 0) :
    8 < B := by
  by_contra! hl
  have he := h 8 ⟨3, by decide, by decide, rfl⟩ hl
  rw [eight.1, eight.2, mul_zero] at he
  omega

end Niceness.Audit
#print axioms Niceness.Audit.eight
#print axioms Niceness.Audit.necessary_cutoff
