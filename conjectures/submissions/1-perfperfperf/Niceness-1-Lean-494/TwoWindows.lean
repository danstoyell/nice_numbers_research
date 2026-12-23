import OneProduct
import ManyLocalized
import UpperComplete

/-! # The exact statement follows from two remaining regional estimates -/
noncomputable section
namespace Niceness.Audit
open Many

theorem of_two_windows {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (paired : ∀ r, LocalizedStep (upper UpperLayout.radius) (middle a) r)
    (strips : ∀ x, 0 < x → x < 1 → ∀ r, LocalizedStep (middle x) (middle (stripNext x)) r) :
    Niceness.conj1 :=
  of_many (actual_many_localized ha ha' UpperLayout.upper_estimate paired strips)

end Niceness.Audit
#print axioms Niceness.Audit.of_two_windows
