import OneRemaining
import SparseAll

/-!
# The remaining estimates involve only the original, unprojected words
-/
noncomputable section
namespace Niceness.Audit
open Joint SparseWork

theorem of_original_products (hf : Circle.ActualFar) (hm : Circle.ActualMany) :
    Niceness.conj1 := by
  have hc : 1 ≤ rate := by norm_num [rate]
  obtain ⟨η,hη,h20,hmain⟩ := all_but_coefficient rate hc
  let p : Params := ⟨rate,η⟩
  have h0 : 0 < p.η := hη
  have h1 : p.η ≤ 1/20 := h20
  have hs := sparse_comparison (p := p) rfl h0 h1
  exact hmain p rfl h0 le_rfl (fixed_of_discrepancy
    (Circle.discrepancy_of_original hc h0.le h1 (density_pos h0) hs hf hm))

end Niceness.Audit
#print axioms Niceness.Audit.of_original_products
