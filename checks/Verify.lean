module

import SignMatrixThresholds

/-! Inspect each public statement and its transitive dependencies on axioms. -/

-- Windows
#check SignMatrixThresholds.Sign
#print axioms SignMatrixThresholds.Sign
#check SignMatrixThresholds.Sign.mul
#print axioms SignMatrixThresholds.Sign.mul
#check SignMatrixThresholds.Sign.pow
#print axioms SignMatrixThresholds.Sign.pow
#check SignMatrixThresholds.Sign.ne
#print axioms SignMatrixThresholds.Sign.ne
#check SignMatrixThresholds.Signs
#print axioms SignMatrixThresholds.Signs
#check SignMatrixThresholds.contrast
#print axioms SignMatrixThresholds.contrast
#check SignMatrixThresholds.forward_difference
#print axioms SignMatrixThresholds.forward_difference
#check SignMatrixThresholds.difference_bound
#print axioms SignMatrixThresholds.difference_bound
#check SignMatrixThresholds.iter_difference
#print axioms SignMatrixThresholds.iter_difference
#check SignMatrixThresholds.iter_difference_bound
#print axioms SignMatrixThresholds.iter_difference_bound
#check SignMatrixThresholds.signed_choose
#print axioms SignMatrixThresholds.signed_choose
#check SignMatrixThresholds.zero_iff_constant
#print axioms SignMatrixThresholds.zero_iff_constant
#check SignMatrixThresholds.Windows
#print axioms SignMatrixThresholds.Windows
#check SignMatrixThresholds.windows_of_pattern
#print axioms SignMatrixThresholds.windows_of_pattern
#check SignMatrixThresholds.windows_iff
#print axioms SignMatrixThresholds.windows_iff

-- Tables
#check SignMatrixThresholds.Word
#print axioms SignMatrixThresholds.Word
#check SignMatrixThresholds.Mat
#print axioms SignMatrixThresholds.Mat
#check SignMatrixThresholds.Table
#print axioms SignMatrixThresholds.Table
#check SignMatrixThresholds.matrix
#print axioms SignMatrixThresholds.matrix
#check SignMatrixThresholds.Invariant
#print axioms SignMatrixThresholds.Invariant
#check SignMatrixThresholds.matrix_invariant
#print axioms SignMatrixThresholds.matrix_invariant
#check SignMatrixThresholds.base
#print axioms SignMatrixThresholds.base
#check SignMatrixThresholds.width
#print axioms SignMatrixThresholds.width
#check SignMatrixThresholds.line
#print axioms SignMatrixThresholds.line
#check SignMatrixThresholds.Signed
#print axioms SignMatrixThresholds.Signed
#check SignMatrixThresholds.Divisible
#print axioms SignMatrixThresholds.Divisible
#check SignMatrixThresholds.Maximal
#print axioms SignMatrixThresholds.Maximal
#check SignMatrixThresholds.Common
#print axioms SignMatrixThresholds.Common
#check SignMatrixThresholds.common_bound
#print axioms SignMatrixThresholds.common_bound
#check SignMatrixThresholds.maximal_gcd
#print axioms SignMatrixThresholds.maximal_gcd
#check SignMatrixThresholds.weight_le
#print axioms SignMatrixThresholds.weight_le
#check SignMatrixThresholds.intersection_bounds
#print axioms SignMatrixThresholds.intersection_bounds
#check SignMatrixThresholds.signed_entries
#print axioms SignMatrixThresholds.signed_entries
#check SignMatrixThresholds.Matches
#print axioms SignMatrixThresholds.Matches
#check SignMatrixThresholds.qrank
#print axioms SignMatrixThresholds.qrank
#check SignMatrixThresholds.small
#print axioms SignMatrixThresholds.small
#check SignMatrixThresholds.volume
#print axioms SignMatrixThresholds.volume
#check SignMatrixThresholds.card_small
#print axioms SignMatrixThresholds.card_small
#check SignMatrixThresholds.rank_add_le
#print axioms SignMatrixThresholds.rank_add_le

-- Lifting
#check SignMatrixThresholds.rank_of_compression
#print axioms SignMatrixThresholds.rank_of_compression
#check SignMatrixThresholds.rank_with_anchor
#print axioms SignMatrixThresholds.rank_with_anchor

-- Incidence
#check SignMatrixThresholds.band
#print axioms SignMatrixThresholds.band
#check SignMatrixThresholds.incidence
#print axioms SignMatrixThresholds.incidence
#check SignMatrixThresholds.descend
#print axioms SignMatrixThresholds.descend
#check SignMatrixThresholds.incidence_independent
#print axioms SignMatrixThresholds.incidence_independent
#check SignMatrixThresholds.incidence_split
#print axioms SignMatrixThresholds.incidence_split

-- Upper
#check SignMatrixThresholds.trunc
#print axioms SignMatrixThresholds.trunc
#check SignMatrixThresholds.trunc_subsets
#print axioms SignMatrixThresholds.trunc_subsets
#check SignMatrixThresholds.truncation
#print axioms SignMatrixThresholds.truncation
#check SignMatrixThresholds.interior_width
#print axioms SignMatrixThresholds.interior_width
#check SignMatrixThresholds.mode
#print axioms SignMatrixThresholds.mode
#check SignMatrixThresholds.phase
#print axioms SignMatrixThresholds.phase
#check SignMatrixThresholds.interior_formula
#print axioms SignMatrixThresholds.interior_formula
#check SignMatrixThresholds.core
#print axioms SignMatrixThresholds.core
#check SignMatrixThresholds.approx
#print axioms SignMatrixThresholds.approx
#check SignMatrixThresholds.approx_matches
#print axioms SignMatrixThresholds.approx_matches
#check SignMatrixThresholds.core_rank
#print axioms SignMatrixThresholds.core_rank
#check SignMatrixThresholds.approx_rank_from_core
#print axioms SignMatrixThresholds.approx_rank_from_core
#check SignMatrixThresholds.approx_rank
#print axioms SignMatrixThresholds.approx_rank
#check SignMatrixThresholds.upper_bound
#print axioms SignMatrixThresholds.upper_bound

-- Witness
#check SignMatrixThresholds.hit
#print axioms SignMatrixThresholds.hit
#check SignMatrixThresholds.witness
#print axioms SignMatrixThresholds.witness
#check SignMatrixThresholds.witness_signed
#print axioms SignMatrixThresholds.witness_signed
#check SignMatrixThresholds.witness_maximal
#print axioms SignMatrixThresholds.witness_maximal
#check SignMatrixThresholds.Pair
#print axioms SignMatrixThresholds.Pair
#check SignMatrixThresholds.pick
#print axioms SignMatrixThresholds.pick
#check SignMatrixThresholds.doubleBlock
#print axioms SignMatrixThresholds.doubleBlock
#check SignMatrixThresholds.Row
#print axioms SignMatrixThresholds.Row
#check SignMatrixThresholds.Col
#print axioms SignMatrixThresholds.Col
#check SignMatrixThresholds.rowWord
#print axioms SignMatrixThresholds.rowWord
#check SignMatrixThresholds.colWord
#print axioms SignMatrixThresholds.colWord
#check SignMatrixThresholds.rectangles
#print axioms SignMatrixThresholds.rectangles
#check SignMatrixThresholds.witness_symm
#print axioms SignMatrixThresholds.witness_symm
#check SignMatrixThresholds.witness_entries
#print axioms SignMatrixThresholds.witness_entries
#check SignMatrixThresholds.witness_anchor
#print axioms SignMatrixThresholds.witness_anchor

-- Middle
#check SignMatrixThresholds.middle_block
#print axioms SignMatrixThresholds.middle_block

-- Lower
#check SignMatrixThresholds.Target
#print axioms SignMatrixThresholds.Target
#check SignMatrixThresholds.rectangles_compress
#print axioms SignMatrixThresholds.rectangles_compress
#check SignMatrixThresholds.enlarged
#print axioms SignMatrixThresholds.enlarged
#check SignMatrixThresholds.enlarged_compress
#print axioms SignMatrixThresholds.enlarged_compress
#check SignMatrixThresholds.witness_lower
#print axioms SignMatrixThresholds.witness_lower
#check SignMatrixThresholds.lower_bound
#print axioms SignMatrixThresholds.lower_bound
#check SignMatrixThresholds.Budget
#print axioms SignMatrixThresholds.Budget
#check SignMatrixThresholds.threshold_bounds
#print axioms SignMatrixThresholds.threshold_bounds

-- Transition
#check SignMatrixThresholds.gap
#print axioms SignMatrixThresholds.gap
#check SignMatrixThresholds.volume_estimate
#print axioms SignMatrixThresholds.volume_estimate
#check SignMatrixThresholds.gap_identity
#print axioms SignMatrixThresholds.gap_identity
#check SignMatrixThresholds.binomial_large
#print axioms SignMatrixThresholds.binomial_large
#check SignMatrixThresholds.test_expansions
#print axioms SignMatrixThresholds.test_expansions
#check SignMatrixThresholds.below_transition
#print axioms SignMatrixThresholds.below_transition
#check SignMatrixThresholds.above_transition
#print axioms SignMatrixThresholds.above_transition
#check SignMatrixThresholds.window_unique
#print axioms SignMatrixThresholds.window_unique

-- Critical
#check SignMatrixThresholds.critical
#print axioms SignMatrixThresholds.critical
#check SignMatrixThresholds.critical_iff_full
#print axioms SignMatrixThresholds.critical_iff_full
#check SignMatrixThresholds.critical_iff
#print axioms SignMatrixThresholds.critical_iff
#check SignMatrixThresholds.critical_transition
#print axioms SignMatrixThresholds.critical_transition
#check SignMatrixThresholds.sign_residues
#print axioms SignMatrixThresholds.sign_residues
#check SignMatrixThresholds.rank_crossing
#print axioms SignMatrixThresholds.rank_crossing

-- Orbits
#check SignMatrixThresholds.realize
#print axioms SignMatrixThresholds.realize
#check SignMatrixThresholds.same_orbit
#print axioms SignMatrixThresholds.same_orbit
#check SignMatrixThresholds.invariant_iff_table
#print axioms SignMatrixThresholds.invariant_iff_table
#check SignMatrixThresholds.table_unique
#print axioms SignMatrixThresholds.table_unique

-- ExactTransition
#check SignMatrixThresholds.volume_remainder
#print axioms SignMatrixThresholds.volume_remainder
#check SignMatrixThresholds.quadratic_separation
#print axioms SignMatrixThresholds.quadratic_separation
#check SignMatrixThresholds.binomial_quartic
#print axioms SignMatrixThresholds.binomial_quartic
#check SignMatrixThresholds.quadratic_identity
#print axioms SignMatrixThresholds.quadratic_identity
#check SignMatrixThresholds.gap_remainder_identity
#print axioms SignMatrixThresholds.gap_remainder_identity
#check SignMatrixThresholds.gap_at_most_edge
#print axioms SignMatrixThresholds.gap_at_most_edge
#check SignMatrixThresholds.six_le_of_quadratic
#print axioms SignMatrixThresholds.six_le_of_quadratic
#check SignMatrixThresholds.edge_cost_large
#print axioms SignMatrixThresholds.edge_cost_large
#check SignMatrixThresholds.edge_cost_small
#print axioms SignMatrixThresholds.edge_cost_small
#check SignMatrixThresholds.edge_cost_below_gap
#print axioms SignMatrixThresholds.edge_cost_below_gap
#check SignMatrixThresholds.below_exact
#print axioms SignMatrixThresholds.below_exact
#check SignMatrixThresholds.above_exact
#print axioms SignMatrixThresholds.above_exact
#check SignMatrixThresholds.exact_crossing
#print axioms SignMatrixThresholds.exact_crossing
#check SignMatrixThresholds.common_congr
#print axioms SignMatrixThresholds.common_congr
#check SignMatrixThresholds.maximal_iff_common
#print axioms SignMatrixThresholds.maximal_iff_common
#check SignMatrixThresholds.MatrixBudget
#print axioms SignMatrixThresholds.MatrixBudget
#check SignMatrixThresholds.matrix_budget_iff
#print axioms SignMatrixThresholds.matrix_budget_iff
#check SignMatrixThresholds.matrix_exact_crossing
#print axioms SignMatrixThresholds.matrix_exact_crossing

-- ExactExamples
#check SignMatrixThresholds.order_two_exception
#print axioms SignMatrixThresholds.order_two_exception
#check SignMatrixThresholds.window_examples
#print axioms SignMatrixThresholds.window_examples

-- Diagonal
#check SignMatrixThresholds.identity_obstruction
#print axioms SignMatrixThresholds.identity_obstruction
#check SignMatrixThresholds.staircase
#print axioms SignMatrixThresholds.staircase
#check SignMatrixThresholds.staircase_maximal
#print axioms SignMatrixThresholds.staircase_maximal
#check SignMatrixThresholds.maximal_exists_iff
#print axioms SignMatrixThresholds.maximal_exists_iff
#check SignMatrixThresholds.Step
#print axioms SignMatrixThresholds.Step
#check SignMatrixThresholds.stepWord
#print axioms SignMatrixThresholds.stepWord
#check SignMatrixThresholds.card_step
#print axioms SignMatrixThresholds.card_step
#check SignMatrixThresholds.staircase_entries
#print axioms SignMatrixThresholds.staircase_entries
#check SignMatrixThresholds.staircase_lower
#print axioms SignMatrixThresholds.staircase_lower
#check SignMatrixThresholds.ends
#print axioms SignMatrixThresholds.ends
#check SignMatrixThresholds.ends_maximal
#print axioms SignMatrixThresholds.ends_maximal
#check SignMatrixThresholds.edge_entries
#print axioms SignMatrixThresholds.edge_entries
#check SignMatrixThresholds.edge_lower
#print axioms SignMatrixThresholds.edge_lower
#check SignMatrixThresholds.short_gap
#print axioms SignMatrixThresholds.short_gap

-- AllOrders
#check SignMatrixThresholds.least_budget
#print axioms SignMatrixThresholds.least_budget
#check SignMatrixThresholds.gap_add_previous
#print axioms SignMatrixThresholds.gap_add_previous
#check SignMatrixThresholds.low_orders
#print axioms SignMatrixThresholds.low_orders
#check SignMatrixThresholds.order_two_family
#print axioms SignMatrixThresholds.order_two_family
#check SignMatrixThresholds.obstruction_all
#print axioms SignMatrixThresholds.obstruction_all
#check SignMatrixThresholds.approximation_all
#print axioms SignMatrixThresholds.approximation_all
#check SignMatrixThresholds.all_orders_crossing
#print axioms SignMatrixThresholds.all_orders_crossing

-- Consequences
#check SignMatrixThresholds.cutoff_signs
#print axioms SignMatrixThresholds.cutoff_signs
#check SignMatrixThresholds.wide_order
#print axioms SignMatrixThresholds.wide_order
#check SignMatrixThresholds.simple_window
#print axioms SignMatrixThresholds.simple_window
#check SignMatrixThresholds.below_simple
#print axioms SignMatrixThresholds.below_simple
#check SignMatrixThresholds.above_simple
#print axioms SignMatrixThresholds.above_simple
#check SignMatrixThresholds.ratio_transition
#print axioms SignMatrixThresholds.ratio_transition
#check SignMatrixThresholds.ratio_crossing
#print axioms SignMatrixThresholds.ratio_crossing
#check SignMatrixThresholds.short_example
#print axioms SignMatrixThresholds.short_example
#check SignMatrixThresholds.order_two_at_twelve
#print axioms SignMatrixThresholds.order_two_at_twelve

-- SmallOrders
#check SignMatrixThresholds.simultaneous_lower
#print axioms SignMatrixThresholds.simultaneous_lower
#check SignMatrixThresholds.punctured
#print axioms SignMatrixThresholds.punctured
#check SignMatrixThresholds.first_contrast
#print axioms SignMatrixThresholds.first_contrast
#check SignMatrixThresholds.punctured_maximal
#print axioms SignMatrixThresholds.punctured_maximal
#check SignMatrixThresholds.punctured_full
#print axioms SignMatrixThresholds.punctured_full
#check SignMatrixThresholds.first_order_exact
#print axioms SignMatrixThresholds.first_order_exact

-- Affine
#check SignMatrixThresholds.trunc_two
#print axioms SignMatrixThresholds.trunc_two
#check SignMatrixThresholds.affine_rank
#print axioms SignMatrixThresholds.affine_rank
#check SignMatrixThresholds.affine_bound
#print axioms SignMatrixThresholds.affine_bound
#check SignMatrixThresholds.two_pattern
#print axioms SignMatrixThresholds.two_pattern
#check SignMatrixThresholds.second_order_upper
#print axioms SignMatrixThresholds.second_order_upper

-- Layers
#check SignMatrixThresholds.Layer
#print axioms SignMatrixThresholds.Layer
#check SignMatrixThresholds.layerBlock
#print axioms SignMatrixThresholds.layerBlock
#check SignMatrixThresholds.layerCost
#print axioms SignMatrixThresholds.layerCost
#check SignMatrixThresholds.Directions
#print axioms SignMatrixThresholds.Directions
#check SignMatrixThresholds.layer_compression
#print axioms SignMatrixThresholds.layer_compression

-- Packing
#check SignMatrixThresholds.extend_lower
#print axioms SignMatrixThresholds.extend_lower
#check SignMatrixThresholds.layer_sum
#print axioms SignMatrixThresholds.layer_sum
#check SignMatrixThresholds.loss
#print axioms SignMatrixThresholds.loss
#check SignMatrixThresholds.packed_staircase
#print axioms SignMatrixThresholds.packed_staircase
#check SignMatrixThresholds.simultaneous_packed
#print axioms SignMatrixThresholds.simultaneous_packed
#check SignMatrixThresholds.second_order_bounds
#print axioms SignMatrixThresholds.second_order_bounds
#check SignMatrixThresholds.packed_at_twelve
#print axioms SignMatrixThresholds.packed_at_twelve

-- Refined
#check SignMatrixThresholds.spare
#print axioms SignMatrixThresholds.spare
#check SignMatrixThresholds.combined
#print axioms SignMatrixThresholds.combined
#check SignMatrixThresholds.combined_maximal
#print axioms SignMatrixThresholds.combined_maximal
#check SignMatrixThresholds.combined_lower
#print axioms SignMatrixThresholds.combined_lower
#check SignMatrixThresholds.spare_sum
#print axioms SignMatrixThresholds.spare_sum
#check SignMatrixThresholds.refined_bounds
#print axioms SignMatrixThresholds.refined_bounds

-- Harmonic
#check SignMatrixThresholds.incl
#print axioms SignMatrixThresholds.incl
#check SignMatrixThresholds.layer_card
#print axioms SignMatrixThresholds.layer_card
#check SignMatrixThresholds.card_between
#print axioms SignMatrixThresholds.card_between
#check SignMatrixThresholds.incl_self
#print axioms SignMatrixThresholds.incl_self
#check SignMatrixThresholds.incl_mul
#print axioms SignMatrixThresholds.incl_mul
#check SignMatrixThresholds.incl_common
#print axioms SignMatrixThresholds.incl_common
#check SignMatrixThresholds.incl_gram
#print axioms SignMatrixThresholds.incl_gram
#check SignMatrixThresholds.Harmonic
#print axioms SignMatrixThresholds.Harmonic
#check SignMatrixThresholds.harmonic_vanish
#print axioms SignMatrixThresholds.harmonic_vanish
#check SignMatrixThresholds.harmonic_gram
#print axioms SignMatrixThresholds.harmonic_gram
#check SignMatrixThresholds.mult
#print axioms SignMatrixThresholds.mult
#check SignMatrixThresholds.harmonic_vectors
#print axioms SignMatrixThresholds.harmonic_vectors
#check SignMatrixThresholds.harmonic_orth
#print axioms SignMatrixThresholds.harmonic_orth
#check SignMatrixThresholds.harmonic_dual
#print axioms SignMatrixThresholds.harmonic_dual

-- Edges
#check SignMatrixThresholds.Binary.K
#print axioms SignMatrixThresholds.Binary.K
#check SignMatrixThresholds.Binary.Edge
#print axioms SignMatrixThresholds.Binary.Edge
#check SignMatrixThresholds.Binary.edge
#print axioms SignMatrixThresholds.Binary.edge
#check SignMatrixThresholds.Binary.entry
#print axioms SignMatrixThresholds.Binary.entry
#check SignMatrixThresholds.Binary.comm
#print axioms SignMatrixThresholds.Binary.comm
#check SignMatrixThresholds.Binary.edgeSum
#print axioms SignMatrixThresholds.Binary.edgeSum
#check SignMatrixThresholds.Binary.sum_star
#print axioms SignMatrixThresholds.Binary.sum_star
#check SignMatrixThresholds.Binary.Vanishes
#print axioms SignMatrixThresholds.Binary.Vanishes
#check SignMatrixThresholds.Binary.compare
#print axioms SignMatrixThresholds.Binary.compare

-- BinaryKernel
#check SignMatrixThresholds.Binary.constant_eval
#print axioms SignMatrixThresholds.Binary.constant_eval
#check SignMatrixThresholds.Binary.even_kernel
#print axioms SignMatrixThresholds.Binary.even_kernel
#check SignMatrixThresholds.Binary.odd_const
#print axioms SignMatrixThresholds.Binary.odd_const
#check SignMatrixThresholds.Binary.unaugmented_kernel
#print axioms SignMatrixThresholds.Binary.unaugmented_kernel
#check SignMatrixThresholds.Binary.augmented_kernel
#print axioms SignMatrixThresholds.Binary.augmented_kernel

-- BinaryRank
#check SignMatrixThresholds.Binary.Nodes
#print axioms SignMatrixThresholds.Binary.Nodes
#check SignMatrixThresholds.Binary.pairMatrix
#print axioms SignMatrixThresholds.Binary.pairMatrix
#check SignMatrixThresholds.Binary.evalMatrix
#print axioms SignMatrixThresholds.Binary.evalMatrix
#check SignMatrixThresholds.Binary.degreeMatrix
#print axioms SignMatrixThresholds.Binary.degreeMatrix
#check SignMatrixThresholds.Binary.augmented
#print axioms SignMatrixThresholds.Binary.augmented
#check SignMatrixThresholds.Binary.pair_rank
#print axioms SignMatrixThresholds.Binary.pair_rank
#check SignMatrixThresholds.Binary.eval_rank
#print axioms SignMatrixThresholds.Binary.eval_rank
#check SignMatrixThresholds.Binary.augmented_rank
#print axioms SignMatrixThresholds.Binary.augmented_rank

-- BinaryBlocks
#check SignMatrixThresholds.Binary.twoSix
#print axioms SignMatrixThresholds.Binary.twoSix
#check SignMatrixThresholds.Binary.threeSeven
#print axioms SignMatrixThresholds.Binary.threeSeven
#check SignMatrixThresholds.Binary.two_six_rank
#print axioms SignMatrixThresholds.Binary.two_six_rank
#check SignMatrixThresholds.Binary.mixed_product
#print axioms SignMatrixThresholds.Binary.mixed_product
#check SignMatrixThresholds.Binary.degree_product
#print axioms SignMatrixThresholds.Binary.degree_product
#check SignMatrixThresholds.Binary.three_seven_rank
#print axioms SignMatrixThresholds.Binary.three_seven_rank

-- CubicCompression
#check SignMatrixThresholds.Binary.Compresses
#print axioms SignMatrixThresholds.Binary.Compresses
#check SignMatrixThresholds.Binary.Dims
#print axioms SignMatrixThresholds.Binary.Dims
#check SignMatrixThresholds.Binary.compress_rank
#print axioms SignMatrixThresholds.Binary.compress_rank
#check SignMatrixThresholds.Binary.Compresses.transpose
#print axioms SignMatrixThresholds.Binary.Compresses.transpose
#check SignMatrixThresholds.Binary.Compresses.append
#print axioms SignMatrixThresholds.Binary.Compresses.append
#check SignMatrixThresholds.Binary.Left
#print axioms SignMatrixThresholds.Binary.Left
#check SignMatrixThresholds.Binary.Right
#print axioms SignMatrixThresholds.Binary.Right
#check SignMatrixThresholds.Binary.Twice
#print axioms SignMatrixThresholds.Binary.Twice
#check SignMatrixThresholds.Binary.Rows
#print axioms SignMatrixThresholds.Binary.Rows
#check SignMatrixThresholds.Binary.Cols
#print axioms SignMatrixThresholds.Binary.Cols
#check SignMatrixThresholds.Binary.Sizes
#print axioms SignMatrixThresholds.Binary.Sizes
#check SignMatrixThresholds.Binary.corner
#print axioms SignMatrixThresholds.Binary.corner
#check SignMatrixThresholds.Binary.blocks
#print axioms SignMatrixThresholds.Binary.blocks
#check SignMatrixThresholds.Binary.blocks_compress
#print axioms SignMatrixThresholds.Binary.blocks_compress
#check SignMatrixThresholds.Binary.sizes_count
#print axioms SignMatrixThresholds.Binary.sizes_count
#check SignMatrixThresholds.Binary.enlarged
#print axioms SignMatrixThresholds.Binary.enlarged
#check SignMatrixThresholds.Binary.enlarged_compress
#print axioms SignMatrixThresholds.Binary.enlarged_compress

-- RankTools
#check SignMatrixThresholds.rank_diagonal_form
#print axioms SignMatrixThresholds.rank_diagonal_form
#check SignMatrixThresholds.rank_blocks
#print axioms SignMatrixThresholds.rank_blocks
#check SignMatrixThresholds.rank_factor
#print axioms SignMatrixThresholds.rank_factor

-- HarmonicBlocks
#check SignMatrixThresholds.Weight
#print axioms SignMatrixThresholds.Weight
#check SignMatrixThresholds.Square
#print axioms SignMatrixThresholds.Square
#check SignMatrixThresholds.Coeff
#print axioms SignMatrixThresholds.Coeff
#check SignMatrixThresholds.onLayer
#print axioms SignMatrixThresholds.onLayer
#check SignMatrixThresholds.Bounded
#print axioms SignMatrixThresholds.Bounded
#check SignMatrixThresholds.Represents
#print axioms SignMatrixThresholds.Represents
#check SignMatrixThresholds.rawBlock
#print axioms SignMatrixThresholds.rawBlock
#check SignMatrixThresholds.raw_support
#print axioms SignMatrixThresholds.raw_support
#check SignMatrixThresholds.harmonic_action
#print axioms SignMatrixThresholds.harmonic_action
#check SignMatrixThresholds.mult_sum
#print axioms SignMatrixThresholds.mult_sum
#check SignMatrixThresholds.harmonic_rank
#print axioms SignMatrixThresholds.harmonic_rank

-- WeightedBlocks
#check SignMatrixThresholds.weighted
#print axioms SignMatrixThresholds.weighted
#check SignMatrixThresholds.ratio
#print axioms SignMatrixThresholds.ratio
#check SignMatrixThresholds.spectral
#print axioms SignMatrixThresholds.spectral
#check SignMatrixThresholds.weighted_support
#print axioms SignMatrixThresholds.weighted_support
#check SignMatrixThresholds.spectral_support
#print axioms SignMatrixThresholds.spectral_support
#check SignMatrixThresholds.scaled_rank
#print axioms SignMatrixThresholds.scaled_rank
#check SignMatrixThresholds.weighted_rank
#print axioms SignMatrixThresholds.weighted_rank
#check SignMatrixThresholds.spectral_rank
#print axioms SignMatrixThresholds.spectral_rank
#check SignMatrixThresholds.spectral_formula
#print axioms SignMatrixThresholds.spectral_formula
#check SignMatrixThresholds.spectral_step
#print axioms SignMatrixThresholds.spectral_step
#check SignMatrixThresholds.rank_combination
#print axioms SignMatrixThresholds.rank_combination
#check SignMatrixThresholds.meanBlock
#print axioms SignMatrixThresholds.meanBlock
#check SignMatrixThresholds.mean_entry
#print axioms SignMatrixThresholds.mean_entry
#check SignMatrixThresholds.mean_step
#print axioms SignMatrixThresholds.mean_step
#check SignMatrixThresholds.truncation_losses
#print axioms SignMatrixThresholds.truncation_losses
#check SignMatrixThresholds.rank_split
#print axioms SignMatrixThresholds.rank_split

-- TruncationRank
#check SignMatrixThresholds.high_mult
#print axioms SignMatrixThresholds.high_mult
#check SignMatrixThresholds.linearPart
#print axioms SignMatrixThresholds.linearPart
#check SignMatrixThresholds.affineMatrix
#print axioms SignMatrixThresholds.affineMatrix
#check SignMatrixThresholds.affine_rep
#print axioms SignMatrixThresholds.affine_rep
#check SignMatrixThresholds.affine_formula
#print axioms SignMatrixThresholds.affine_formula
#check SignMatrixThresholds.truncation_rank
#print axioms SignMatrixThresholds.truncation_rank

-- Interpolation
#check SignMatrixThresholds.binomial_interpolation
#print axioms SignMatrixThresholds.binomial_interpolation
#check SignMatrixThresholds.ZSquare
#print axioms SignMatrixThresholds.ZSquare
#check SignMatrixThresholds.ZCoeff
#print axioms SignMatrixThresholds.ZCoeff
#check SignMatrixThresholds.rational
#print axioms SignMatrixThresholds.rational
#check SignMatrixThresholds.wt
#print axioms SignMatrixThresholds.wt
#check SignMatrixThresholds.integer_representation
#print axioms SignMatrixThresholds.integer_representation
#check SignMatrixThresholds.integralAffine
#print axioms SignMatrixThresholds.integralAffine
#check SignMatrixThresholds.integral_affine
#print axioms SignMatrixThresholds.integral_affine
#check SignMatrixThresholds.AffineResidue
#print axioms SignMatrixThresholds.AffineResidue
#check SignMatrixThresholds.residue_expansion
#print axioms SignMatrixThresholds.residue_expansion
#check SignMatrixThresholds.affine_lift_reduction
#print axioms SignMatrixThresholds.affine_lift_reduction

-- InteriorDegree
#check SignMatrixThresholds.InteriorDegree
#print axioms SignMatrixThresholds.InteriorDegree
#check SignMatrixThresholds.degree_representation
#print axioms SignMatrixThresholds.degree_representation
#check SignMatrixThresholds.approx_degree
#print axioms SignMatrixThresholds.approx_degree
#check SignMatrixThresholds.full_block_bound
#print axioms SignMatrixThresholds.full_block_bound
#check SignMatrixThresholds.corner_bound
#print axioms SignMatrixThresholds.corner_bound

-- SymmetryWitness
#check SignMatrixThresholds.splitLength
#print axioms SignMatrixThresholds.splitLength
#check SignMatrixThresholds.split_exists
#print axioms SignMatrixThresholds.split_exists
#check SignMatrixThresholds.numPart
#print axioms SignMatrixThresholds.numPart
#check SignMatrixThresholds.denPart
#print axioms SignMatrixThresholds.denPart
#check SignMatrixThresholds.parts
#print axioms SignMatrixThresholds.parts
#check SignMatrixThresholds.balanced_parity
#print axioms SignMatrixThresholds.balanced_parity
#check SignMatrixThresholds.intercept
#print axioms SignMatrixThresholds.intercept
#check SignMatrixThresholds.slope
#print axioms SignMatrixThresholds.slope
#check SignMatrixThresholds.symmetryTable
#print axioms SignMatrixThresholds.symmetryTable
#check SignMatrixThresholds.symmetry_maximal
#print axioms SignMatrixThresholds.symmetry_maximal
#check SignMatrixThresholds.signed_congruence
#print axioms SignMatrixThresholds.signed_congruence
#check SignMatrixThresholds.levelP
#print axioms SignMatrixThresholds.levelP
#check SignMatrixThresholds.levelQ
#print axioms SignMatrixThresholds.levelQ
#check SignMatrixThresholds.symmetry_residue
#print axioms SignMatrixThresholds.symmetry_residue

-- MeanRank
#check SignMatrixThresholds.parity_zero
#print axioms SignMatrixThresholds.parity_zero
#check SignMatrixThresholds.parity_one
#print axioms SignMatrixThresholds.parity_one
#check SignMatrixThresholds.mean_full
#print axioms SignMatrixThresholds.mean_full

-- SlopeRank
#check SignMatrixThresholds.slope_rank
#print axioms SignMatrixThresholds.slope_rank
#check SignMatrixThresholds.affine_forced
#print axioms SignMatrixThresholds.affine_forced

-- ShortLengths
#check SignMatrixThresholds.central_support
#print axioms SignMatrixThresholds.central_support
#check SignMatrixThresholds.central_rank
#print axioms SignMatrixThresholds.central_rank
#check SignMatrixThresholds.central_weighted
#print axioms SignMatrixThresholds.central_weighted
#check SignMatrixThresholds.high_pos
#print axioms SignMatrixThresholds.high_pos
#check SignMatrixThresholds.invariant_forced
#print axioms SignMatrixThresholds.invariant_forced

-- FreeLift
#check SignMatrixThresholds.pixel
#print axioms SignMatrixThresholds.pixel
#check SignMatrixThresholds.contrastSet
#print axioms SignMatrixThresholds.contrastSet
#check SignMatrixThresholds.interaction
#print axioms SignMatrixThresholds.interaction
#check SignMatrixThresholds.centered_product
#print axioms SignMatrixThresholds.centered_product
#check SignMatrixThresholds.shared_affine_rank
#print axioms SignMatrixThresholds.shared_affine_rank
#check SignMatrixThresholds.free_affine_lift
#print axioms SignMatrixThresholds.free_affine_lift
#check SignMatrixThresholds.second_free_upper
#print axioms SignMatrixThresholds.second_free_upper

-- SymmetryCost
#check SignMatrixThresholds.FreeBudget
#print axioms SignMatrixThresholds.FreeBudget
#check SignMatrixThresholds.free_iff
#print axioms SignMatrixThresholds.free_iff
#check SignMatrixThresholds.free_of_invariant
#print axioms SignMatrixThresholds.free_of_invariant
#check SignMatrixThresholds.least_free
#print axioms SignMatrixThresholds.least_free
#check SignMatrixThresholds.first_free
#print axioms SignMatrixThresholds.first_free
#check SignMatrixThresholds.order_two_exact
#print axioms SignMatrixThresholds.order_two_exact
#check SignMatrixThresholds.symmetry_cost
#print axioms SignMatrixThresholds.symmetry_cost
#check SignMatrixThresholds.order_two_cost
#print axioms SignMatrixThresholds.order_two_cost
#check SignMatrixThresholds.free_crossing
#print axioms SignMatrixThresholds.free_crossing
#check SignMatrixThresholds.twelve_exact
#print axioms SignMatrixThresholds.twelve_exact

-- SharperBounds
#check SignMatrixThresholds.tailCost
#print axioms SignMatrixThresholds.tailCost
#check SignMatrixThresholds.cost
#print axioms SignMatrixThresholds.cost
#check SignMatrixThresholds.tail_count
#print axioms SignMatrixThresholds.tail_count
#check SignMatrixThresholds.tail_zero
#print axioms SignMatrixThresholds.tail_zero
#check SignMatrixThresholds.degree_rank
#print axioms SignMatrixThresholds.degree_rank
#check SignMatrixThresholds.precision_bound
#print axioms SignMatrixThresholds.precision_bound
#check SignMatrixThresholds.cost_single_layer
#print axioms SignMatrixThresholds.cost_single_layer
#check SignMatrixThresholds.cost_four
#print axioms SignMatrixThresholds.cost_four
#check SignMatrixThresholds.budgets_together
#print axioms SignMatrixThresholds.budgets_together
#check SignMatrixThresholds.example_twenty_six
#print axioms SignMatrixThresholds.example_twenty_six

-- CubicWindows
#check SignMatrixThresholds.three_formula
#print axioms SignMatrixThresholds.three_formula
#check SignMatrixThresholds.three_words
#print axioms SignMatrixThresholds.three_words
#check SignMatrixThresholds.cubic_period
#print axioms SignMatrixThresholds.cubic_period
#check SignMatrixThresholds.cubic_example
#print axioms SignMatrixThresholds.cubic_example
#check SignMatrixThresholds.cubic_data
#print axioms SignMatrixThresholds.cubic_data

-- CubicWitness
#check SignMatrixThresholds.Binary.omitted
#print axioms SignMatrixThresholds.Binary.omitted
#check SignMatrixThresholds.Binary.rest
#print axioms SignMatrixThresholds.Binary.rest
#check SignMatrixThresholds.Binary.rest_iff
#print axioms SignMatrixThresholds.Binary.rest_iff
#check SignMatrixThresholds.Binary.near
#print axioms SignMatrixThresholds.Binary.near
#check SignMatrixThresholds.Binary.paired
#print axioms SignMatrixThresholds.Binary.paired
#check SignMatrixThresholds.Binary.table
#print axioms SignMatrixThresholds.Binary.table
#check SignMatrixThresholds.Binary.symmetric
#print axioms SignMatrixThresholds.Binary.symmetric
#check SignMatrixThresholds.Binary.cubic_maximal
#print axioms SignMatrixThresholds.Binary.cubic_maximal
#check SignMatrixThresholds.Binary.leftSet
#print axioms SignMatrixThresholds.Binary.leftSet
#check SignMatrixThresholds.Binary.rightSet
#print axioms SignMatrixThresholds.Binary.rightSet
#check SignMatrixThresholds.Binary.sides
#print axioms SignMatrixThresholds.Binary.sides
#check SignMatrixThresholds.Binary.row
#print axioms SignMatrixThresholds.Binary.row
#check SignMatrixThresholds.Binary.col
#print axioms SignMatrixThresholds.Binary.col
#check SignMatrixThresholds.Binary.left_size
#print axioms SignMatrixThresholds.Binary.left_size
#check SignMatrixThresholds.Binary.right_size
#print axioms SignMatrixThresholds.Binary.right_size
#check SignMatrixThresholds.Binary.inactive
#print axioms SignMatrixThresholds.Binary.inactive
#check SignMatrixThresholds.Binary.cubic_entries
#print axioms SignMatrixThresholds.Binary.cubic_entries

-- CubicLower
#check SignMatrixThresholds.Binary.omitted_sum
#print axioms SignMatrixThresholds.Binary.omitted_sum
#check SignMatrixThresholds.Binary.rest_sum
#print axioms SignMatrixThresholds.Binary.rest_sum
#check SignMatrixThresholds.Binary.penalty
#print axioms SignMatrixThresholds.Binary.penalty
#check SignMatrixThresholds.Binary.rwrd
#print axioms SignMatrixThresholds.Binary.rwrd
#check SignMatrixThresholds.Binary.cwrd
#print axioms SignMatrixThresholds.Binary.cwrd
#check SignMatrixThresholds.Binary.cubic_lower
#print axioms SignMatrixThresholds.Binary.cubic_lower

-- CubicUpper
#check SignMatrixThresholds.spectral_obstruction
#print axioms SignMatrixThresholds.spectral_obstruction
#check SignMatrixThresholds.cubic_lift
#print axioms SignMatrixThresholds.cubic_lift

-- CubicCrossing
#check SignMatrixThresholds.cubicCost
#print axioms SignMatrixThresholds.cubicCost
#check SignMatrixThresholds.cubic_identity
#print axioms SignMatrixThresholds.cubic_identity
#check SignMatrixThresholds.cubic_bounds
#print axioms SignMatrixThresholds.cubic_bounds
#check SignMatrixThresholds.cubic_exact_odd
#print axioms SignMatrixThresholds.cubic_exact_odd
#check SignMatrixThresholds.cubic_large
#print axioms SignMatrixThresholds.cubic_large
#check SignMatrixThresholds.cubic_small
#print axioms SignMatrixThresholds.cubic_small
#check SignMatrixThresholds.cubic_crossing
#print axioms SignMatrixThresholds.cubic_crossing

-- BoundaryExamples
#check SignMatrixThresholds.exceptional
#print axioms SignMatrixThresholds.exceptional
#check SignMatrixThresholds.ninth_example
#print axioms SignMatrixThresholds.ninth_example
#check SignMatrixThresholds.precision_cap_needed
#print axioms SignMatrixThresholds.precision_cap_needed

-- SymmetryQuestion
#check SignMatrixThresholds.PositiveCost
#print axioms SignMatrixThresholds.PositiveCost
#check SignMatrixThresholds.HigherEvenCost
#print axioms SignMatrixThresholds.HigherEvenCost
#check SignMatrixThresholds.positive_cost_iff
#print axioms SignMatrixThresholds.positive_cost_iff
#check SignMatrixThresholds.even_cost_bound
#print axioms SignMatrixThresholds.even_cost_bound

-- EightCenter
#check SignMatrixThresholds.Eight.location
#print axioms SignMatrixThresholds.Eight.location
#check SignMatrixThresholds.Eight.center
#print axioms SignMatrixThresholds.Eight.center

-- EightWitness
#check SignMatrixThresholds.Eight.invariant_upper
#print axioms SignMatrixThresholds.Eight.invariant_upper
#check SignMatrixThresholds.Eight.exponent
#print axioms SignMatrixThresholds.Eight.exponent
#check SignMatrixThresholds.Eight.signs
#print axioms SignMatrixThresholds.Eight.signs
#check SignMatrixThresholds.Eight.signs_maximal
#print axioms SignMatrixThresholds.Eight.signs_maximal
#check SignMatrixThresholds.Eight.subtractRows
#print axioms SignMatrixThresholds.Eight.subtractRows
#check SignMatrixThresholds.Eight.pattern
#print axioms SignMatrixThresholds.Eight.pattern
#check SignMatrixThresholds.Eight.subtraction
#print axioms SignMatrixThresholds.Eight.subtraction
#check SignMatrixThresholds.Eight.coeff
#print axioms SignMatrixThresholds.Eight.coeff
#check SignMatrixThresholds.Eight.perturbed
#print axioms SignMatrixThresholds.Eight.perturbed
#check SignMatrixThresholds.Eight.normalized_representation
#print axioms SignMatrixThresholds.Eight.normalized_representation

-- EightMinors
#check SignMatrixThresholds.Eight.invariant_rank
#print axioms SignMatrixThresholds.Eight.invariant_rank
#check SignMatrixThresholds.Eight.invariant_lower
#print axioms SignMatrixThresholds.Eight.invariant_lower
#check SignMatrixThresholds.Eight.invariant_exact
#print axioms SignMatrixThresholds.Eight.invariant_exact

-- EightFreeLift
#check SignMatrixThresholds.Eight.binary
#print axioms SignMatrixThresholds.Eight.binary
#check SignMatrixThresholds.Eight.binary_zero
#print axioms SignMatrixThresholds.Eight.binary_zero
#check SignMatrixThresholds.Eight.binary_invariant
#print axioms SignMatrixThresholds.Eight.binary_invariant
#check SignMatrixThresholds.Eight.binary_lift
#print axioms SignMatrixThresholds.Eight.binary_lift

-- EightDimsDefs
#check SignMatrixThresholds.Eight.Mid
#print axioms SignMatrixThresholds.Eight.Mid
#check SignMatrixThresholds.Eight.mono
#print axioms SignMatrixThresholds.Eight.mono
#check SignMatrixThresholds.Eight.V
#print axioms SignMatrixThresholds.Eight.V
#check SignMatrixThresholds.Eight.tau
#print axioms SignMatrixThresholds.Eight.tau
#check SignMatrixThresholds.Eight.tau_self
#print axioms SignMatrixThresholds.Eight.tau_self
#check SignMatrixThresholds.Eight.flipMid
#print axioms SignMatrixThresholds.Eight.flipMid
#check SignMatrixThresholds.Eight.fixed
#print axioms SignMatrixThresholds.Eight.fixed
#check SignMatrixThresholds.Eight.diffs
#print axioms SignMatrixThresholds.Eight.diffs

-- EightFreeSupport
#check SignMatrixThresholds.Eight.binary_support
#print axioms SignMatrixThresholds.Eight.binary_support

-- EightFreeRank
#check SignMatrixThresholds.Eight.binary_bound
#print axioms SignMatrixThresholds.Eight.binary_bound

-- EightDims
#check SignMatrixThresholds.Eight.diffs_bound
#print axioms SignMatrixThresholds.Eight.diffs_bound
#check SignMatrixThresholds.Eight.fixed_bound
#print axioms SignMatrixThresholds.Eight.fixed_bound
#check SignMatrixThresholds.Eight.maskLabel
#print axioms SignMatrixThresholds.Eight.maskLabel
#check SignMatrixThresholds.Eight.act
#print axioms SignMatrixThresholds.Eight.act
#check SignMatrixThresholds.Eight.flip_group
#print axioms SignMatrixThresholds.Eight.flip_group
#check SignMatrixThresholds.Eight.orbit_data
#print axioms SignMatrixThresholds.Eight.orbit_data
#check SignMatrixThresholds.Eight.readMid
#print axioms SignMatrixThresholds.Eight.readMid
#check SignMatrixThresholds.Eight.orbit_relations
#print axioms SignMatrixThresholds.Eight.orbit_relations
#check SignMatrixThresholds.Eight.fixed_dim
#print axioms SignMatrixThresholds.Eight.fixed_dim
#check SignMatrixThresholds.Eight.diffs_dim
#print axioms SignMatrixThresholds.Eight.diffs_dim

-- EightFree
#check SignMatrixThresholds.Eight.free_upper
#print axioms SignMatrixThresholds.Eight.free_upper

-- HigherCost
#check SignMatrixThresholds.order_four_cost
#print axioms SignMatrixThresholds.order_four_cost
#check SignMatrixThresholds.higher_even_cost
#print axioms SignMatrixThresholds.higher_even_cost
#check SignMatrixThresholds.EvenCubicCost
#print axioms SignMatrixThresholds.EvenCubicCost

-- HarmonicCutoff
#check SignMatrixThresholds.common_iff_coeff
#print axioms SignMatrixThresholds.common_iff_coeff
#check SignMatrixThresholds.spectral_tail_iff
#print axioms SignMatrixThresholds.spectral_tail_iff
#check SignMatrixThresholds.TailLift
#print axioms SignMatrixThresholds.TailLift
#check SignMatrixThresholds.harmonic_cutoff
#print axioms SignMatrixThresholds.harmonic_cutoff
#check SignMatrixThresholds.maximal_cutoff
#print axioms SignMatrixThresholds.maximal_cutoff
#check SignMatrixThresholds.maximal_iff_cutoff
#print axioms SignMatrixThresholds.maximal_iff_cutoff
#check SignMatrixThresholds.maximal_cutoff_four
#print axioms SignMatrixThresholds.maximal_cutoff_four
#check SignMatrixThresholds.cutoff_no_windows
#print axioms SignMatrixThresholds.cutoff_no_windows
#check SignMatrixThresholds.cutoff_counterexample
#print axioms SignMatrixThresholds.cutoff_counterexample

-- HarmonicBlocks
#check SignMatrixThresholds.instDecidableOnLayer
#print axioms SignMatrixThresholds.instDecidableOnLayer
