import ManyWindows
import ManyTransfer
import ManyPicks
import CarryUniform

/-! # Regional reduction with the carry estimate discharged -/
noncomputable section
namespace Niceness.Audit.Many
open Niceness.Audit.Circle

theorem carry_uniform : CarryUniform := fun s hs _ hq hqu => Carry.word_uniform s hs hq hqu

theorem actual_many {a ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (top : Top (upper ε))
    (paired : ∀ r, Transition (upper ε) (middle a) r)
    (strips : ∀ x, 0 < x → x < 1 → ∀ r, Transition (middle x) (middle (stripNext x)) r) :
    ActualMany :=
  actual_of_packets carry_uniform ha ha' top paired strips

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.structured_test
#print axioms Niceness.Audit.Many.to_packet
#print axioms Niceness.Audit.Many.actual_many
