import MordellWaring.Main

/-! Check the four public theorem types against the locked specification.
Print the transitive dependencies of the headlines and the main proof steps. -/
open MordellWaring

example : Spec.mordell_waring_poly := mordell_waring_poly
example : Spec.short_dual_primitive_embedding := short_dual_primitive_embedding
example : Spec.large_minimum_and_scaling_embedding := large_minimum_and_scaling_embedding
example : Spec.order_pythagoras_poly := order_pythagoras_poly

#print axioms MordellWaring.mordell_waring_poly
#print axioms MordellWaring.short_dual_primitive_embedding
#print axioms MordellWaring.large_minimum_and_scaling_embedding
#print axioms MordellWaring.order_pythagoras_poly
#print axioms MordellWaring.PrimitiveGram.torsion_free
#print axioms MordellWaring.phi_lower_bound
#print axioms MordellWaring.gZ_bound
#print axioms MordellWaring.pythagoras_bound
#print axioms MordellWaring.order_module_pairings
#print axioms MordellWaring.radix_four_squares
#print axioms MordellWaring.Chain.kernel_basis
#print axioms MordellWaring.sherman_morrison
#print axioms MordellWaring.barrier_step
#print axioms MordellWaring.round_row
#print axioms MordellWaring.pivot_residual
#print axioms MordellWaring.cube_bound
#print axioms MordellWaring.Reduced.record_bound
#print axioms MordellWaring.dual_flag
#print axioms MordellWaring.rank_model
#print axioms MordellWaring.eutactic_support
#print axioms MordellWaring.compress
#print axioms MordellWaring.L_ceiling
#print axioms MordellWaring.radix_ceiling
#print axioms MordellWaring.linear_thresholds
#print axioms MordellWaring.order_rational_pairings
#print axioms MordellWaring.shortDual_iff_last_record
#print axioms MordellWaring.dual_projection_intersection
#print axioms MordellWaring.rank_model_surjective
#print axioms MordellWaring.scaling_primitive_image
#print axioms MordellWaring.failures_iff_posDef
#print axioms MordellWaring.compress_rank
#print axioms MordellWaring.order_free_pairings
#print axioms MordellWaring.order_generated_pairings
