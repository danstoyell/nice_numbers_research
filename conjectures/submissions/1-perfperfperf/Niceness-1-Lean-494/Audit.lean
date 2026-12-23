import Exact
import OnlyStrips
import PairedRates
import PairedCancel
import TwoWindows
import OneProduct
import ManyScalarProduct
import ManyGrid
import UpperSlopeComplete
import UpperDigit
import TwoProducts
import CarryFar
import ManyElim
import ManyApprox
import UpperSlopeGap
import OneRemaining
import Binary
import Costs
import Dual
import Floors
import GroupRows
import Strips
import CubeAxes
import Joint
import JointHeight

import FiniteBound
import Contour
import Exterior

/-! The early reports document intermediate reductions. The final reports cover
the closed proof of conjecture one and its expansion in the original counting functions. -/
namespace Niceness.Audit

#print Niceness.conj1
#print Joint.Discrepancy
#print Joint.MainEvaluation
#check Joint.reduction
#print axioms Joint.reduction

#print Joint.Mixing
#print Joint.ExteriorEstimate
#check Joint.from_three_estimates
#print axioms Joint.from_three_estimates
#print Joint.Bounds
#check Joint.fixed_accuracy
#print axioms Joint.fixed_accuracy
#print axioms Joint.finite_bounds
#print axioms Joint.finite_conclusion
#print axioms Joint.legal_bands
#print axioms Joint.has_room
#print axioms Joint.hist_swap
#print axioms Joint.extract
#print axioms Joint.kernel_symm
#print axioms Joint.actual_extract
#print axioms Joint.projected_extract
#print axioms Joint.discrepancy_eq
#print axioms Joint.uniform_of_projection
#print axioms Joint.main_of_parts
#print axioms Joint.multiplicity
#print axioms Joint.assignments_bounds
#print axioms Joint.sum_words
#print axioms Joint.local_tokens
#print axioms Joint.pointwise_of_tokens
#print axioms Completion.card_injections
#print axioms Completion.weighted_completion
#print axioms Completion.completion_count_injections
#print axioms Completion.D_level_one
#print axioms Completion.sum_Z
#print axioms Completion.projected_normalized
#print axioms Exterior.matching_signs
#print axioms Exterior.sign_transfer
#print axioms Exterior.completion_ratio
#print axioms Exterior.comparison_to_cutoff
#print axioms Contour.common_of_split
#print axioms Contour.contour_inputs
#print axioms Contour.singleton_bound
#print axioms Contour.coefficient_rate
#print axioms q_zero_eq_niceList
#print axioms q_one_eq_sum
#print axioms sieve_pos_on_family
#print axioms ratio_tendsto_four_on_family
#print axioms conj1_of_uniform_relative_error

#print axioms JointHeight.shift_identity
#print axioms JointHeight.shift_length
#check JointHeight.contradiction
#print axioms JointHeight.contradiction
#check cubePhase_contradiction
#print axioms cubePhase_contradiction
#print axioms cubePhase_x
#print axioms cubePhase_xv
#print axioms cube_sparse_bound
#print axioms cube_frequency_separation

#check Dual.norm_approximation
#print axioms Dual.norm_approximation
#check FloorRow.remove_grouped_floors
#print axioms FloorRow.remove_grouped_floors
#check strip_finite_cover
#print axioms strip_finite_cover
#check square_frequency_separation
#print axioms square_frequency_separation
#check strip_frequency_separation
#print axioms strip_frequency_separation
#check Costs.cancellation_of_growth
#print axioms Costs.cancellation_of_growth

#print axioms Energy.bounded_approximation
#print axioms ShiftExpr.pin_on_support
#print axioms cornerDiff_floor_polynomial
#print axioms Pivot.strict_descent
#print axioms Elimination.total_depth
#print axioms Elimination.empty_at_bound
#print axioms Interval.cauchy_interval
#print axioms Row.remove_row
#print axioms Row.remove_all_rows
#print axioms sparse_sum_lattice
#print axioms sparse_sum_size
#print axioms squarePhase_x
#print axioms squarePhase_v
#print axioms low_strip_gap
#print axioms high_strip_gap
#print axioms Binary.discard_by_region
#print axioms Costs.sparse_fourier_cost
#print axioms niceList_length_le_cost
#print axioms not_conj2_of_growth

end Niceness.Audit

namespace Niceness.Audit
#print Joint.FixedError
#print Joint.Achievable
#check Joint.mixing_exponential
#print axioms Joint.mixing_exponential
#print axioms Joint.permutation_l1
#print axioms Joint.Perm.dense_bound
#print axioms Joint.Perm.sparse_bound
#print axioms Joint.Perm.large_sieve_pair
#check Low.eventual_exterior
#print axioms Low.eventual_exterior
#print axioms Low.exterior_bound
#print axioms Circle.coefficient_from_masks
#print axioms Circle.uniform_approx
#print axioms Circle.discrepancy_of_character
#check Joint.all_but_coefficient
#print axioms Joint.all_but_coefficient
#check Joint.of_coefficient
#print axioms Joint.of_coefficient
#print Circle.ManyEstimates
#print Circle.FarEstimate
#print Circle.SparseEstimate
#check Joint.of_product_estimates
#print axioms Joint.of_product_estimates
end Niceness.Audit

namespace Niceness.Audit
#print Circle.ActualFar
#print Circle.ActualMany
#print axioms Weyl.masked_average
#print axioms SparseWork.sparse_comparison
#print axioms Circle.discrepancy_of_original
#print axioms Carry.gap
#print axioms Carry.word_far
#print axioms Many.eliminate_fin
#print axioms Many.split
#print axioms UpperSlope.sparse
#print axioms UpperSlope.ratio_gap
#check of_original_products
#print axioms of_original_products
end Niceness.Audit

namespace Niceness.Audit
#print axioms Carry.word_uniform
#print axioms Core.power_conversion
#print axioms Core.direct
#print axioms Core.estimate
#print axioms Core.actual_far
#print axioms Core.prior
#print axioms UpperSlope.Blocks.dyadic_average
#print axioms Upper.compare_four
#print axioms Many.actual_many
#print Core.middle
#print Many.Bound
#print Many.Local
#print Remaining
#check of_many
#print axioms of_many
#check of_remaining
#print axioms of_remaining
end Niceness.Audit

namespace Niceness.Audit
#print axioms Upper.cell_actual
#print axioms UpperSlope.Selection.pool
#print axioms Bucket.reduction
#print axioms UpperLayout.plenty
#print axioms UpperLayout.upper_estimate
#print axioms Many.actual_many_localized
#print Many.Localized
#print Many.LocalizedStep
#check of_two_windows
#print axioms of_two_windows
end Niceness.Audit

#print axioms Niceness.Audit.PairedLayout.paired
#print axioms Niceness.Audit.of_strips
#print axioms Niceness.Audit.StripLayout.Pick.weighted
#print axioms Niceness.Audit.StripLayout.strips
#print Niceness.conj1
#check Niceness.conjecture_one
#print axioms Niceness.conjecture_one
#print last_two_labels
#print axioms last_two_labels
#print last_two_labels_expanded
#print axioms last_two_labels_expanded
