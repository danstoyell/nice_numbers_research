import PairedChoice
import TwoWindows

noncomputable section
namespace Niceness.Audit
open Many

theorem of_strips (strips : ∀ x, 0 < x → x < 1 → ∀ r,
    LocalizedStep (middle x) (middle (stripNext x)) r) : Niceness.conj1 :=
  of_two_windows (a:=PairedLayout.radius) (by unfold PairedLayout.radius; norm_num)
    (by unfold PairedLayout.radius; norm_num) PairedLayout.paired strips

end Niceness.Audit
#print axioms Niceness.Audit.of_strips
