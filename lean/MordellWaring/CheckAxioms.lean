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

/-! The six further public types are frozen in ExponentSpec. -/
example : ExponentSpec.signed_count := signed_count
example : ExponentSpec.pair_recovery := pair_recovery
example : ExponentSpec.power_obstruction := power_obstruction
example : ExponentSpec.gram_lower_bound := gram_lower_bound
example : ExponentSpec.gZ_lower_bound := gZ_lower_bound
example : ExponentSpec.growth_exponent := growth_exponent

#print axioms MordellWaring.signed_count
#print axioms MordellWaring.pair_recovery
#print axioms MordellWaring.power_obstruction
#print axioms MordellWaring.gram_lower_bound
#print axioms MordellWaring.gZ_lower_bound
#print axioms MordellWaring.growth_exponent
#print axioms MordellWaring.gZ_coe
#print axioms MordellWaring.gZ_nat_spec
#print axioms MordellWaring.gZ_nat_lower_bound
#print axioms MordellWaring.gZ_nat_upper_bound
#print axioms MordellWaring.Incidence.contain
#print axioms MordellWaring.Incidence.Test.increment
#print axioms MordellWaring.Incidence.Test.moment
#print axioms MordellWaring.Incidence.Test.fixed_draw
#print axioms MordellWaring.Incidence.multiplicity
#print axioms MordellWaring.Incidence.Sizes.separation
#print axioms MordellWaring.Incidence.hard_list
#print axioms MordellWaring.Incidence.lift_rows
