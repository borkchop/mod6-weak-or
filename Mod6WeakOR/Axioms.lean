import Mod6WeakOR.CountVector
import Mod6WeakOR.ClassCap
import Mod6WeakOR.EvenCube
import Mod6WeakOR.QLinear
import Mod6WeakOR.CubeLemmas
import Mod6WeakOR.CountingEngine
import Mod6WeakOR.Sections6to9
import Mod6WeakOR.QuadraticBound
import Mod6WeakOR.EntropyStep
import Mod6WeakOR.EntropyGeneral
import Mod6WeakOR.DegreeBounds
import Mod6WeakOR.CubicDesign
import Mod6WeakOR.XorObstruction
import Mod6WeakOR.EmbeddingBarrier
import Mod6WeakOR.BiasedBarrier
import Mod6WeakOR.SupportRank
import Mod6WeakOR.KernelAcid
import Mod6WeakOR.RefitObstruction
import Mod6WeakOR.Mod3Bridge
import Mod6WeakOR.WeightLayer
import Mod6WeakOR.CoupledGap
import Mod6WeakOR.SharpLinear
import Mod6WeakOR.Wave3Symmetric
import Mod6WeakOR.CubicConstant
import Mod6WeakOR.EvenCubeSharp
import Mod6WeakOR.OriginSeparator
import Mod6WeakOR.GateDual
import Mod6WeakOR.CubicGate
import Mod6WeakOR.BadLine
import Mod6WeakOR.FanoWeight
import Mod6WeakOR.GateTransfer
import Mod6WeakOR.FlatWeight
import Mod6WeakOR.FanoColumns
import Mod6WeakOR.FanoTwo
import Mod6WeakOR.FlatProductAttack
import Mod6WeakOR.CubicShift
import Mod6WeakOR.SliceCombination
import Mod6WeakOR.CubicExtremals
import Mod6WeakOR.CubicLower
import Mod6WeakOR.QuarticExtremals
import Mod6WeakOR.FanoFour
import Mod6WeakOR.BlockSep
import Mod6WeakOR.QuadBlocks
import Mod6WeakOR.FanoRank
import Mod6WeakOR.QuarticLinear
import Mod6WeakOR.QuarticEighth
import Mod6WeakOR.SymQuartic
import Mod6WeakOR.QuadTwoSided
import Mod6WeakOR.WittIsotropic
import Mod6WeakOR.PolarRankFour
import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.FlatWeightSharp
import Mod6WeakOR.QuarticFifth
import Mod6WeakOR.PinnedWitt
import Mod6WeakOR.PolarRankTwoComplete
import Mod6WeakOR.PolarPlane
import Mod6WeakOR.E123N28
import Mod6WeakOR.GluedCover
import Mod6WeakOR.FourParity
import Mod6WeakOR.PolarRankSix
import Mod6WeakOR.MultiParity
import Mod6WeakOR.PolarRankGeneral
import Mod6WeakOR.PolarRankEight
import Mod6WeakOR.QuarticSixthAllM
import Mod6WeakOR.CubicNonFlat
import Mod6WeakOR.ShiftGainScaling
import Mod6WeakOR.CubicIntegrability
import Mod6WeakOR.TwistCorrelation
import Mod6WeakOR.LayerCorrelation
import Mod6WeakOR.ActiveSlice
import Mod6WeakOR.DerivativeBlockLower
import Mod6WeakOR.AnalyticPadding
import Mod6WeakOR.BinaryIndicatorRank
import Mod6WeakOR.H3CosetCollapse
import Mod6WeakOR.CodeWeight
import Mod6WeakOR.CodeWeightLower
import Mod6WeakOR.CutWeakOR
import Mod6WeakOR.CutM6Exact
import Mod6WeakOR.WLocalCaps
import Mod6WeakOR.CodeWeightOps
import Mod6WeakOR.BlockCap
import Mod6WeakOR.NormFormCap
import Mod6WeakOR.Deg3SymKill
import Mod6WeakOR.GluedFlatObstruction
import Mod6WeakOR.QuadraticNormCap
import Mod6WeakOR.LinearRankCap
import Mod6WeakOR.Deg3LocalRigidity
import Mod6WeakOR.SubcubeCovering
import Mod6WeakOR.TwoBlockRecords
import Mod6WeakOR.UnrestrictedDerivativeN28
import Mod6WeakOR.CoeffCorrelation
import Mod6WeakOR.RecursiveGlue
import Mod6WeakOR.VanishingEnlargement
import Mod6WeakOR.ActiveShiftReduction
import Mod6WeakOR.DerivativeCrossing
import Mod6WeakOR.EnlargedSeparatorN28
import Mod6WeakOR.QuadraticRestriction
import Mod6WeakOR.QuadraticExtension
import Mod6WeakOR.TraceCubicGate
import Mod6WeakOR.Wave24fTB
import Mod6WeakOR.Wave24gFlatCeiling
import Mod6WeakOR.MatchingVectorsZ6
import Mod6WeakOR.FlatWeakORCeiling

/-! Axiom check for the main theorems. Each should print exactly
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms Mod6Statements.countVector_reduction
#print axioms Mod6Statements.class_size_cap
#print axioms Mod6Statements.evenCubeOriginIndicator_degree_ge
#print axioms Mod6Statements.qLinear_zeroCoeff_card_le
#print axioms Mod6Statements.qLinear_oneCoeff_card_le
#print axioms Mod6Statements.qLinear_card_le
#print axioms Mod6Statements.cube_lemma_P2
#print axioms Mod6Statements.cube_lemma_P3
#print axioms Mod6Statements.base_N_zero_left
#print axioms Mod6Statements.base_N_zero_right
#print axioms Mod6Statements.counting_engine
#print axioms Mod6Statements.quadratic_q_subspace_card_le
#print axioms Mod6Statements.quadratic_exists_vanishing_submodule
#print axioms Mod6Statements.quadratic_weakORPair_card_le

/-! Section 12 (Muse v9): entropy step and quadratic linear bound. -/
#print axioms Mod6Statements.card_le_of_pow_two_le_sum_choose
#print axioms Mod6Statements.quadratic_weakORPair_card_le_linear

/-! Section 13 (Muse v10): general entropy step. -/
#print axioms Mod6Statements.le_of_pow_two_le_sum_choose
#print axioms Mod6Statements.quadratic_q_subspace_dim_le_of_weakORPair

/-! Exact degree budget. -/
#print axioms Mod6Statements.cwSum_eq
#print axioms Mod6Statements.quartic_cwSum
#print axioms Mod6Statements.quartic_stop_iff
#print axioms Mod6Statements.quartic_cube_lt
#print axioms Mod6Statements.cwSum_add_le_choose
#print axioms Mod6Statements.cw_factorial_lt

/-! Complement extension and zero subspaces. -/
#print axioms Mod6Statements.CW.diff_insert
#print axioms Mod6Statements.CW.diff_sum
#print axioms Mod6Statements.CW.rep_mono_map
#print axioms Mod6Statements.CW.rep_diff_mono
#print axioms Mod6Statements.CW.rep_diff
#print axioms Mod6Statements.CW.diff_zero
#print axioms Mod6Statements.CW.shift_zero
#print axioms Mod6Statements.CW.basis_subsets
#print axioms Mod6Statements.CW.common_zero
#print axioms Mod6Statements.CW.extend_in_complement
#print axioms Mod6Statements.CW.step
#print axioms Mod6Statements.cohen_tal_general
#print axioms Mod6Statements.weakORPair_cwSum

/-! Quartic and fixed-degree lower bounds. -/
#print axioms Mod6Statements.quartic_zero_subspace_exact
#print axioms Mod6Statements.quartic_zero_subspace
#print axioms Mod6Statements.quartic_weakORPair_degree_lower
#print axioms Mod6Statements.cwRoot_sub_lt
#print axioms Mod6Statements.fixed_degree_zero_subspace
#print axioms Mod6Statements.fixed_degree_weakORPair_degree_lower
#print axioms Mod6Statements.fixed_degree_zero_subspace_omega
#print axioms Mod6Statements.fixed_degree_weakORPair_omega
#print axioms Mod6Statements.weakORPair_cwSum_bound
#print axioms Mod6Statements.quartic_weakORPair_exact
#print axioms Mod6Statements.fixed_degree_zero_subspace_asymptotic
#print axioms Mod6Statements.fixed_degree_weakORPair_asymptotic

/-! Translation descent, pointed designs and weak-OR lower bounds. -/
#print axioms Mod6Statements.Design.translate
#print axioms Mod6Statements.Design.product
#print axioms Mod6Statements.Design.alt_zero
#print axioms Mod6Statements.Design.delta_bound
#print axioms Mod6Statements.Design.Isolates.descend
#print axioms Mod6Statements.Design.separator_bound
#print axioms Mod6Statements.Design.mon_low
#print axioms Mod6Statements.Design.lift_column
#print axioms Mod6Statements.Design.mem_zeros
#print axioms Mod6Statements.Design.delta_not_mem
#print axioms Mod6Statements.Design.weights
#print axioms Mod6Statements.Design.face_design
#print axioms Mod6Statements.Design.zeros_card
#print axioms Mod6Statements.Design.cubic_delta_not_mem
#print axioms Mod6Statements.Design.cubic_design
#print axioms Mod6Statements.Design.cubic_small_design
#print axioms Mod6Statements.Design.cubic_linear_design
#print axioms Mod6Statements.Design.face_size_vs_choose
#print axioms Mod6Statements.Design.cubic_sparse_design
#print axioms Mod6Statements.Design.eval_low
#print axioms Mod6Statements.Design.polynomial_bound
#print axioms Mod6Statements.Design.weakOR_bound
#print axioms Mod6Statements.Design.cubic_weakOR_bound

/-! XOR batch weights and weak-pair witnesses. -/
#print axioms Mod6Statements.XorCost.forced_delta
#print axioms Mod6Statements.XorCost.Complete.recode
#print axioms Mod6Statements.XorCost.mass
#print axioms Mod6Statements.XorCost.no_omitted_slots
#print axioms Mod6Statements.XorCost.degree_bound
#print axioms Mod6Statements.XorCost.all_slots
#print axioms Mod6Statements.XorCost.weighted_bound
#print axioms Mod6Statements.XorCost.batch_budget
#print axioms Mod6Statements.XorCost.batch_lower
#print axioms Mod6Statements.XorCost.live_budget
#print axioms Mod6Statements.XorCost.full_batch
#print axioms Mod6Statements.XorCost.slot_card
#print axioms Mod6Statements.XorCost.slot_le
#print axioms Mod6Statements.XorCost.slot_inj
#print axioms Mod6Statements.XorCost.probe_address
#print axioms Mod6Statements.XorCost.probe_nonzero
#print axioms Mod6Statements.XorCost.twoZeros_eval
#print axioms Mod6Statements.XorCost.realize
#print axioms Mod6Statements.XorCost.uniform_rule

/-! Shattering, finite menus and disjoint-block embeddings. -/
#print axioms Mod6Statements.Embedding.alternating
#print axioms Mod6Statements.Embedding.missing_sum
#print axioms Mod6Statements.Embedding.extend_span
#print axioms Mod6Statements.Embedding.all_columns
#print axioms Mod6Statements.Embedding.origin_le
#print axioms Mod6Statements.Embedding.shatter_of_origin
#print axioms Mod6Statements.Embedding.mem_slots
#print axioms Mod6Statements.Embedding.slots_card
#print axioms Mod6Statements.Embedding.recover
#print axioms Mod6Statements.Embedding.vanish_bound
#print axioms Mod6Statements.Embedding.count_menu
#print axioms Mod6Statements.Embedding.avoid_menu
#print axioms Mod6Statements.Embedding.origin_menu
#print axioms Mod6Statements.Embedding.lift_shatters
#print axioms Mod6Statements.Embedding.avoid_disjoint
#print axioms Mod6Statements.Embedding.template_count
#print axioms Mod6Statements.Embedding.all_layers
#print axioms Mod6Statements.Embedding.pow_margin
#print axioms Mod6Statements.Embedding.layer_cost
#print axioms Mod6Statements.Embedding.logarithmic_barrier
#print axioms Mod6Statements.Embedding.mod_shatters
#print axioms Mod6Statements.Embedding.moduli_barrier
#print axioms Mod6Statements.Embedding.cancel_missing
#print axioms Mod6Statements.Embedding.sum_on_top
#print axioms Mod6Statements.Embedding.zeros_shatter
#print axioms Mod6Statements.Embedding.decode_onto
#print axioms Mod6Statements.Embedding.lower_degree_barrier

/-! Sparse binary words and proper zero-set exclusion. -/
#print axioms Mod6Statements.Embedding.even_sum
#print axioms Mod6Statements.Embedding.LowWord.compl
#print axioms Mod6Statements.Embedding.LowWord.union
#print axioms Mod6Statements.Embedding.simp_bit
#print axioms Mod6Statements.Embedding.lift_independent
#print axioms Mod6Statements.Embedding.low_restricted
#print axioms Mod6Statements.Embedding.low_zeros
#print axioms Mod6Statements.Embedding.mass_insert
#print axioms Mod6Statements.Embedding.LowWord.shatters
#print axioms Mod6Statements.Embedding.trace_injective
#print axioms Mod6Statements.Embedding.small_trace
#print axioms Mod6Statements.Embedding.mem_smallWords
#print axioms Mod6Statements.Embedding.smallWords_count
#print axioms Mod6Statements.Embedding.candidates_count
#print axioms Mod6Statements.Embedding.candidates_shatter
#print axioms Mod6Statements.Embedding.density_barrier
#print axioms Mod6Statements.Embedding.no_proper_word
#print axioms Mod6Statements.Embedding.same_degree_barrier
#print axioms Mod6Statements.Embedding.weighted_volume
#print axioms Mod6Statements.Embedding.volume_bound
#print axioms Mod6Statements.Embedding.numeric_test
#print axioms Mod6Statements.Embedding.ball_count
#print axioms Mod6Statements.Embedding.explicit_barrier

-- Support size, binary interpolation and simultaneous exclusion
#print axioms Mod6Statements.Embedding.prefix_empty
#print axioms Mod6Statements.Embedding.prefix_single
#print axioms Mod6Statements.Embedding.prefix_zero
#print axioms Mod6Statements.Embedding.prefix_split
#print axioms Mod6Statements.Embedding.prefix_unit
#print axioms Mod6Statements.Embedding.prefix_delta
#print axioms Mod6Statements.Embedding.prefix_add
#print axioms Mod6Statements.Embedding.LowWord.xor
#print axioms Mod6Statements.Embedding.gate_mass
#print axioms Mod6Statements.Embedding.LowWord.gate
#print axioms Mod6Statements.Embedding.merge_inj
#print axioms Mod6Statements.Embedding.merge_spread
#print axioms Mod6Statements.Embedding.split_slices
#print axioms Mod6Statements.Embedding.constant_spread
#print axioms Mod6Statements.Embedding.rank_by_size
#print axioms Mod6Statements.Embedding.zeros_injective
#print axioms Mod6Statements.Embedding.bad_product
#print axioms Mod6Statements.Embedding.bad_rank
#print axioms Mod6Statements.Embedding.average_trace
#print axioms Mod6Statements.Embedding.mem_shelf
#print axioms Mod6Statements.Embedding.shelf_count
#print axioms Mod6Statements.Embedding.shelf_min
#print axioms Mod6Statements.Embedding.lift_inj
#print axioms Mod6Statements.Embedding.image_size
#print axioms Mod6Statements.Embedding.images_count
#print axioms Mod6Statements.Embedding.failure_bound
#print axioms Mod6Statements.Embedding.union_cap
#print axioms Mod6Statements.Embedding.avoid_failures
#print axioms Mod6Statements.Embedding.low_minimum
#print axioms Mod6Statements.Embedding.sized_density
#print axioms Mod6Statements.Embedding.size_no_proper_word

#print axioms Mod6Statements.Embedding.support_barrier

#print axioms Mod6Statements.Embedding.proper_origin_cap
#print axioms Mod6Statements.Embedding.support_lower

-- The quadratic separator and the minimal-support reduction
#print axioms Mod6Statements.Design.mixed_product
#print axioms Mod6Statements.Design.polar_sum
#print axioms Mod6Statements.Design.sign_low
#print axioms Mod6Statements.Design.parity_gate
#print axioms Mod6Statements.Design.polar_triangle
#print axioms Mod6Statements.Design.active_weight
#print axioms Mod6Statements.Design.next_point
#print axioms Mod6Statements.Design.quadratic_separator
#print axioms Mod6Statements.Embedding.lift_origin_columns
#print axioms Mod6Statements.Embedding.quadratic_origin
#print axioms Mod6Statements.Embedding.origin_restrict
#print axioms Mod6Statements.Embedding.minimal_reduction

/-! Refit obstruction: parity exit doubles, even-9 degree is 4, origin
indicator degree equals the number of points. -/
#print axioms Mod6Statements.even9_minDegree_eq
#print axioms Mod6Statements.originIndicator_minDegree_eq
#print axioms Mod6Statements.parity_pivot_ident_zero
#print axioms Mod6Statements.oddParity9_exit_ratio_eq_two

/-! Mod-3 bridge: symmetric Lucas jump versus the exact degree-10 obstruction. -/
#print axioms Mod6Statements.e1e2_eval_eq_zero_iff
#print axioms Mod6Statements.no_symmetric_obstruction_degree_le_26
#print axioms Mod6Statements.const_zero_of_dual
#print axioms Mod6Statements.no_obstruction_degree_le_9
#print axioms Mod6Statements.f3Obstruction_degree_28

/-! Weight-layer origin degree (global F₃ Hilbert attack). -/
#print axioms Mod6Statements.weightMultiple_origin_degree_ge
#print axioms Mod6Statements.weightMultiple_origin_degree_le
#print axioms Mod6Statements.choose_pow3_decomp
#print axioms Mod6Statements.choose_pow3_zmod
#print axioms Mod6Statements.choose_pow3_middle
#print axioms Mod6Statements.fullWeight_origin_degree_eq

/-! Coupled `(q, F)` lift and the degree-2 separator gap on five points. -/
#print axioms Mod6Statements.coupledLift_eval_eq_zero_iff
#print axioms Mod6Statements.weakORPair_iff_coupledLift
#print axioms Mod6Statements.booleanCube_tripleSum_eq_derivative
#print axioms Mod6Statements.tb5_weakORPair
#print axioms Mod6Statements.tb5_no_degree_one_partner
#print axioms Mod6Statements.tb5_square_gap

/-! Sharp linear separator and the mod-4 cubic witness. -/
#print axioms Mod6Statements.linearParity_separator_degree_ge
#print axioms Mod6Statements.linearParity_card_le
#print axioms Mod6Statements.qLinear_card_le_sharp

/-! Wave 3: symmetric regime r = d. -/
#print axioms Mod6Statements.elemSym4_coordinate_degree_stays
#print axioms Mod6Statements.elemSym4_first_moment_at_two
#print axioms Mod6Statements.elemSym4_first_moment_at_three
#print axioms Mod6Statements.ct_budget_dim_le
#print axioms Mod6Statements.ct_scale_degree_one_survives
#print axioms Mod6Statements.ct_scale_entropy_allows_one
#print axioms Mod6Statements.axKatz_exponent_exceeds_subspace_budget
#print axioms Mod6Statements.blockBudget_quadratic_threshold
#print axioms Mod6Statements.density_not_difference_closed
#print axioms Mod6Statements.matching_weakOR_of_le_five
#print axioms Mod6Statements.matching_fails_of_ge_six
#print axioms Mod6Statements.matching_not_symmetric
#print axioms Mod6Statements.matching10_degree_lt_sqrt

/-! Cubic block constant. -/
#print axioms Mod6Statements.e1PlusE2PlusE3_blockCount
#print axioms Mod6Statements.e1PlusE2PlusE3_le_four_mul_K_add_three
#print axioms Mod6Statements.seven_fullQuad_two_blocks

/-! Reed-Muller minimal supports: sharp even-cube degree on the Kummer
family, and the degree-`2` witness on the weight-`mod 4` support in seven
variables. -/
#print axioms Mod6Statements.evenCubeOriginIndicator_degree_eq
#print axioms Mod6Statements.modFourSeven_origin_degree_le_two
#print axioms Mod6Statements.coordinateSubcube_degree_ge

/-! Flat hitting and polarization. -/
#print axioms Mod6Statements.bp_nonzero_card
#print axioms Mod6Statements.subspace_sum_low_degree
#print axioms Mod6Statements.no_origin_separator
#print axioms Mod6Statements.quadratic_no_low_degree_origin_separator
#print axioms Mod6Statements.cubic_no_low_degree_origin_separator
#print axioms Mod6Statements.quadratic_origin_separator_degree_ge
#print axioms Mod6Statements.cubic_origin_separator_degree_ge
#print axioms Mod6Statements.weakOR_ground_le
#print axioms Mod6Statements.quadratic_weakOR_ground_le
#print axioms Mod6Statements.cubic_weakOR_ground_le
#print axioms Mod6Statements.quadratic_derivative_supports_not_all_heavy

-- GateDual
#print axioms Mod6Statements.Design.supp_vec
#print axioms Mod6Statements.Design.vec_supp
#print axioms Mod6Statements.Design.vec_nil
#print axioms Mod6Statements.Design.mob_insert
#print axioms Mod6Statements.Design.mob_inv
#print axioms Mod6Statements.Design.low_of_mob
#print axioms Mod6Statements.Design.gate_farkas
#print axioms Mod6Statements.Design.zero_moment
#print axioms Mod6Statements.Design.dual_to_separator
#print axioms Mod6Statements.Design.gate_obstruction
#print axioms Mod6Statements.Design.gate_duality
#print axioms Mod6Statements.Design.gate_design_iff

-- CubicGate
#print axioms Mod6Statements.Design.bit_cancel
#print axioms Mod6Statements.Design.polarD_origin
#print axioms Mod6Statements.Design.polarD_self
#print axioms Mod6Statements.Design.polarD_formula
#print axioms Mod6Statements.Design.polarD_degree
#print axioms Mod6Statements.Design.polarD_second
#print axioms Mod6Statements.Design.radical_shift
#print axioms Mod6Statements.Design.quadratic_part_add
#print axioms Mod6Statements.Design.derivative_line
#print axioms Mod6Statements.Design.factor_cheap
#print axioms Mod6Statements.Design.factor_line
#print axioms Mod6Statements.Design.star_line
#print axioms Mod6Statements.Design.plane_mono
#print axioms Mod6Statements.Design.active_costly
#print axioms Mod6Statements.Design.erase_ne
#print axioms Mod6Statements.Design.active_plane
#print axioms Mod6Statements.Design.fano_separator

-- BadLine
#print axioms Mod6Statements.Design.BadLine.pair_deg
#print axioms Mod6Statements.Design.BadLine.triple_deg
#print axioms Mod6Statements.Design.BadLine.cubic
#print axioms Mod6Statements.Design.BadLine.g_zero
#print axioms Mod6Statements.Design.BadLine.atom_low
#print axioms Mod6Statements.Design.BadLine.one_low
#print axioms Mod6Statements.Design.BadLine.all_points
#print axioms Mod6Statements.Design.BadLine.low12
#print axioms Mod6Statements.Design.BadLine.vanish12
#print axioms Mod6Statements.Design.BadLine.expensive12
#print axioms Mod6Statements.Design.BadLine.low68
#print axioms Mod6Statements.Design.BadLine.vanish68
#print axioms Mod6Statements.Design.BadLine.expensive68
#print axioms Mod6Statements.Design.BadLine.low72
#print axioms Mod6Statements.Design.BadLine.vanish72
#print axioms Mod6Statements.Design.BadLine.expensive72
#print axioms Mod6Statements.Design.BadLine.shift_sum
#print axioms Mod6Statements.Design.BadLine.counterexample
#print axioms Mod6Statements.Design.BadLine.off_low
#print axioms Mod6Statements.Design.BadLine.align_low
#print axioms Mod6Statements.Design.BadLine.five_low
#print axioms Mod6Statements.Design.BadLine.upper12
#print axioms Mod6Statements.Design.BadLine.upper68
#print axioms Mod6Statements.Design.BadLine.upper72
#print axioms Mod6Statements.Design.BadLine.exact_line

-- FanoWeight
#print axioms Mod6Statements.Design.contraction_sum
#print axioms Mod6Statements.Design.line_face
#print axioms Mod6Statements.Design.active_one
#print axioms Mod6Statements.Design.contraction_forced
#print axioms Mod6Statements.Design.line_weight
#print axioms Mod6Statements.Design.seven_weights
#print axioms Mod6Statements.Design.cubic_fano_weight
#print axioms Mod6Statements.Design.cubic_fano_origin
#print axioms Mod6Statements.Design.cubic_fano_weakOR

-- GateTransfer
#print axioms Mod6Statements.Design.active_short
#print axioms Mod6Statements.Design.plane_transfer
#print axioms Mod6Statements.Design.short_iff_costly
#print axioms Mod6Statements.Design.plane_weakOR
#print axioms Mod6Statements.Design.weighted_cubic_design
#print axioms Mod6Statements.Design.switch_low
#print axioms Mod6Statements.Design.transverse_period
#print axioms Mod6Statements.Design.costly_face

-- FlatWeight
#print axioms Mod6Statements.Design.low_representation
#print axioms Mod6Statements.Design.low_small_support
#print axioms Mod6Statements.Design.active_d_flat
#print axioms Mod6Statements.Design.binary_pullback
#print axioms Mod6Statements.Design.cube_parity
#print axioms Mod6Statements.Design.linear_times_binary
#print axioms Mod6Statements.Design.flatChar_normal
#print axioms Mod6Statements.Design.flatChar_add
#print axioms Mod6Statements.Design.flatBits_sum
#print axioms Mod6Statements.Design.flatChar_kernel
#print axioms Mod6Statements.Design.balanced_count
#print axioms Mod6Statements.Design.normalKer_card
#print axioms Mod6Statements.Design.flat_charge
#print axioms Mod6Statements.Design.flat_total_weight
#print axioms Mod6Statements.Design.flat_rounding
#print axioms Mod6Statements.Design.flat_gate_sum
#print axioms Mod6Statements.Design.flat_product
#print axioms Mod6Statements.Design.flat_forced
#print axioms Mod6Statements.Design.hyperplane_weight
#print axioms Mod6Statements.Design.flat_weight
#print axioms Mod6Statements.Design.flat_origin
#print axioms Mod6Statements.Design.weakOR_pointSep
#print axioms Mod6Statements.Design.flat_weakOR
#print axioms Mod6Statements.Design.quartic_flat_weight
#print axioms Mod6Statements.Design.quartic_flat_origin
#print axioms Mod6Statements.Design.quartic_flat_weakOR
#print axioms Mod6Statements.Design.cubic_flat_weight
#print axioms Mod6Statements.Design.cubic_flat_weakOR

-- FanoColumns
#print axioms Mod6Statements.Design.period_eval
#print axioms Mod6Statements.Design.partition_eval
#print axioms Mod6Statements.Design.free_column
#print axioms Mod6Statements.Design.block_gates
#print axioms Mod6Statements.Design.free_column_bound
#print axioms Mod6Statements.Design.colBits_total
#print axioms Mod6Statements.Design.short_column_size
#print axioms Mod6Statements.Design.short_zero_bits
#print axioms Mod6Statements.Design.fano_cover
#print axioms Mod6Statements.Design.fano_cover_count
#print axioms Mod6Statements.Design.fano_column_bound
#print axioms Mod6Statements.Design.shiftCols_le_of_forms
#print axioms Mod6Statements.Design.fano_forms_bound
#print axioms Mod6Statements.Design.few_columns_separator
#print axioms Mod6Statements.Design.few_columns_weakOR

-- FanoTwo
#print axioms Mod6Statements.Design.split_sign
#print axioms Mod6Statements.Design.triple_low
#print axioms Mod6Statements.Design.three_signs
#print axioms Mod6Statements.Design.joint_count
#print axioms Mod6Statements.Design.joint_eval
#print axioms Mod6Statements.Design.two_form_gate
#print axioms Mod6Statements.Design.one_product_gate
#print axioms Mod6Statements.Design.no_one_product_plane
#print axioms Mod6Statements.Design.one_product_separator
/-! Flat-product barrier. The factor `2^k` is sharp at the first doubling:
degree 1 needs four bits for a 2-flat, degree 2 needs six, and on six bits
the product of a dead 2-flat has reduced degree exactly 4. -/
#print axioms Mod6Statements.sharpLin_no_two_flat
#print axioms Mod6Statements.sharpQuad_no_two_flat
#print axioms Mod6Statements.sharpQuad_originSep
#print axioms Mod6Statements.cube_coeff
#print axioms Mod6Statements.deadFlat_no_certificate
#print axioms Mod6Statements.deadFlat_no_low_certificate
#print axioms Mod6Statements.deadFlat_product_degree_four
#print axioms Mod6Statements.polar_beats_flat_hitting

/-! Cubic shift gates. The quarter bound is conditional on `SumFreeGate`. -/
#print axioms Mod6Statements.Design.no_separator_of_uniform_gate
#print axioms Mod6Statements.Design.no_separator_of_sumfree_gate
#print axioms Mod6Statements.Design.gateBudget_strict
#print axioms Mod6Statements.Embedding.origin_quarter_of_sumfree_gate
#print axioms Mod6Statements.fraction_ground_le
#print axioms Mod6Statements.weakOR_ground_le_of_origin_lower
#print axioms Mod6Statements.symmetric_sqrt_ground
#print axioms Mod6Statements.hamWt_fano
#print axioms Mod6Statements.four_shift_weights_attain_full
#print axioms Mod6Statements.edgeHits_additive_triple
#print axioms Mod6Statements.edgeHits_fano
#print axioms Mod6Statements.cubic_edge_hits_not_all_heavy

/-! Translate combinations. The product degree `l.length * d` is sharp. -/
#print axioms Mod6Statements.translate_product_can_collapse
#print axioms Mod6Statements.flat_product_degree_bound_sharp
#print axioms Mod6Statements.square_sum_misses_a_zero

/-! Sharp non-symmetric minimal extremals at the degree floor.
The floor `⌊M/(d+1)⌋` is achieved, and it is the inequality that does
not move. The heavy-flat bound on second-derivative linear supports
fails on both witnesses. -/
#print axioms Mod6Statements.puncturedCubic_kernel
#print axioms Mod6Statements.puncturedCubic_minimalZeros
#print axioms Mod6Statements.puncturedCubic_not_symmetric
#print axioms Mod6Statements.puncturedCubic_originSep
#print axioms Mod6Statements.puncturedCubic_originLE_two
#print axioms Mod6Statements.puncturedCubic_heavy_flat
#print axioms Mod6Statements.puncturedCubic_third_derivative_nonzero
#print axioms Mod6Statements.cubic_fin8_not_originLE_one
#print axioms Mod6Statements.puncturedCubic_origin_degree_eq_two
#print axioms Mod6Statements.quartic_originSep
#print axioms Mod6Statements.quartic_originLE_two
#print axioms Mod6Statements.quartic_not_originLE_one
#print axioms Mod6Statements.quartic_origin_degree_eq_two
#print axioms Mod6Statements.quartic_degree_four
#print axioms Mod6Statements.quartic_not_symmetric
#print axioms Mod6Statements.quartic_heavy_flat
#print axioms Mod6Statements.quartic_third_derivative_nonzero
#print axioms Mod6Statements.quartic_kernel
#print axioms Mod6Statements.quartic_minimalZeros
#print axioms Mod6Statements.quartic_coeff_zero_of_vanish


/-! Three-parity gates. The sign search is a finite check inside the
kernel. Rank at most two feeds the flat gate; the degree-blind
statements need only that every positive derivative admits some gate. -/
#print axioms Mod6Statements.Design.parity_gate_of_signs
#print axioms Mod6Statements.Design.three_parity_gate
#print axioms Mod6Statements.Design.flat_parity_gate
#print axioms Mod6Statements.Design.gated_separator
#print axioms Mod6Statements.Design.gated_weakOR


/-! Disjoint degree-d monomials: one coordinate deletion per block. -/
#print axioms Mod6Statements.Design.cover_separator
#print axioms Mod6Statements.Design.pure_matching_separator
#print axioms Mod6Statements.Design.pure_matching_linear
#print axioms Mod6Statements.Design.pure_matching_weakOR
#print axioms Mod6Statements.Design.pure_matching_weakOR_linear
#print axioms Mod6Statements.Design.pure_quartic_separator
#print axioms Mod6Statements.Design.pure_quartic_weakOR


/-! Quadratic blocks. Cliques, matchings, and one-product forms. -/
#print axioms Mod6Statements.Design.gateAt_mono
#print axioms Mod6Statements.Design.block_xor_gate
#print axioms Mod6Statements.Design.low_subst
#print axioms Mod6Statements.Design.gate_subst
#print axioms Mod6Statements.Design.cliqueQuad_quadratic
#print axioms Mod6Statements.Design.clique_gate
#print axioms Mod6Statements.Design.clique_not_five
#print axioms Mod6Statements.Design.clique_gate_exact
#print axioms Mod6Statements.Design.clique_origin
#print axioms Mod6Statements.Design.clique_third_sharp
#print axioms Mod6Statements.Design.clique_minor_gate
#print axioms Mod6Statements.Design.match_gate
#print axioms Mod6Statements.Design.match_origin
#print axioms Mod6Statements.Design.clique_match_block
#print axioms Mod6Statements.Design.linear_block_eleven
#print axioms Mod6Statements.Design.linear_block_origin
#print axioms Mod6Statements.Design.one_product_gate_eleven
#print axioms Mod6Statements.Design.one_product_basis_not_costly
#print axioms Mod6Statements.Design.linear_basis_not_costly


-- FanoRank: coordinate structure for arbitrary polar rank.
-- Rank is even and at most 2*((N-1)/2); pairs occur 0 or 4 times.
#print axioms Mod6Statements.Design.gate_of_live_coords
#print axioms Mod6Statements.Design.costly_live_coords
#print axioms Mod6Statements.Design.bilinear_vanishing_gate
#print axioms Mod6Statements.Design.fano_derivative_sum
#print axioms Mod6Statements.Design.fano_pair_multiplicity
#print axioms Mod6Statements.Design.fano_edge_sum
#print axioms Mod6Statements.Design.fano_edge_sum_le
#print axioms Mod6Statements.Design.fano_edge_sum_twelve
#print axioms Mod6Statements.Design.deriv_polar_rank_even
#print axioms Mod6Statements.Design.deriv_polar_rank_le
#print axioms Mod6Statements.Design.deriv_polar_rank_at_twelve


/-! Witt isotropic subspaces. Rank `2r` gives an isotropic subspace of
codimension `r`; the derivative is linear there. Polar rank `≤ 4` is three
linear forms, and zero columns feed `three_parity_gate`. -/
#print axioms Mod6Statements.Design.hamming_sign_degree
#print axioms Mod6Statements.Design.hamming_sign_not_degree_one
#print axioms Mod6Statements.Design.witt_maximal_isotropic
#print axioms Mod6Statements.Design.witt_deriv_isotropic
#print axioms Mod6Statements.Design.isotropic_deriv_linear
#print axioms Mod6Statements.Design.witt_deriv_vanish
#print axioms Mod6Statements.Design.witt_rank_le_four_forms
#print axioms Mod6Statements.Design.witt_rank_six_vanish
#print axioms Mod6Statements.Design.witt_zero_column_gate
#print axioms Mod6Statements.Design.witt_forms_weakOR
#print axioms Mod6Statements.Design.witt_zero_column_weakOR


/-! Quartic origin degree. Every quartic on at most twenty variables has
origin degree at least `⌊M / 7⌋`. The symmetric quartic `e₁ + e₄` has
origin degree at least `⌊M / 8⌋` for every `M`, by a block-constant character.
For `M ≤ 609` symmetric and two-block certificates give `⌊M / 5⌋`.
Disjoint 5-bit `F₉` characters give `⌊M / 5⌋` for every `M`. -/
#print axioms Mod6Statements.quartic_fin9_not_originLE_one
#print axioms Mod6Statements.quartic_origin_ge_two
#print axioms Mod6Statements.quartic_not_originLE_zero
#print axioms Mod6Statements.quartic_small_seventh
#print axioms Mod6Statements.quartic_weakOR_seventh
#print axioms Mod6Statements.e1e4_origin_ge_eighth
#print axioms Mod6Statements.e1e4_weakOR_eighth
#print axioms Mod6Statements.e1e4_originDegree_ge_fifth
#print axioms Mod6Statements.e1e4_origin_ge_fifth
#print axioms Mod6Statements.e1e4_weakOR_fifth
#print axioms Mod6Statements.e1e4_origin_ge_fifth_all
#print axioms Mod6Statements.e1e4_originDegree_ge_fifth_all
#print axioms Mod6Statements.e1e4_weakOR_fifth_all


/-! Symmetric quartic `σ₁ + σ₄`. Origin degree exactly 2 for `7 ≤ M ≤ 14`,
and the ratio `2/14` is strictly below the ten-variable extremal ratio `2/10`. -/
#print axioms Mod6Statements.symQuartic_originSep
#print axioms Mod6Statements.symQuartic_originLE_two
#print axioms Mod6Statements.symQuartic_not_originLE_one
#print axioms Mod6Statements.symQuartic_origin_degree_eq_two
#print axioms Mod6Statements.symQuartic_degree_four
#print axioms Mod6Statements.symQuartic_ratio_lt_ten
#print axioms Mod6Statements.symQuartic_fourteen

/-! Two-sided universal `e₂`. Disjoint 4-blocks give `⌊n/4⌋`, and the
Lucas truncation gives degree `3^{2m+1}-1` on `3^{2m+2}-1` variables. -/
#print axioms Mod6Statements.QuadTwoSided.e2_origin_ge_fourth
#print axioms Mod6Statements.QuadTwoSided.e2_weakOR_fourth
#print axioms Mod6Statements.QuadTwoSided.e2_lucas_upper
#print axioms Mod6Statements.QuadTwoSided.e2_eighty_upper
/-! Coupled equivalence, origin-degree monotonicity, and period amplification. -/
#print axioms Mod6Statements.CoupledEquiv.weakOR_to_origin_sep
#print axioms Mod6Statements.CoupledEquiv.origin_sep_to_weakOR
#print axioms Mod6Statements.CoupledEquiv.coupled_equiv_bound
#print axioms Mod6Statements.CoupledEquiv.origin_sep_monotone
#print axioms Mod6Statements.CoupledEquiv.weakOR_monotone
#print axioms Mod6Statements.CoupledEquiv.originDegree_monotone
#print axioms Mod6Statements.CoupledEquiv.symE2_originDegree_mono
#print axioms Mod6Statements.CoupledEquiv.symE14_originDegree_mono
#print axioms Mod6Statements.CoupledEquiv.period_weakOR
#print axioms Mod6Statements.CoupledEquiv.period_ratio
#print axioms Mod6Statements.CoupledEquiv.sumBit_weakOR_five
#print axioms Mod6Statements.CoupledEquiv.compose_degree_obstruction

/-! Flat-weight constants, sharpened by the 2-adic residue of `N`. -/
#print axioms Mod6Statements.Design.flat_weight_half_sharp
#print axioms Mod6Statements.Design.flat_origin_half_sharp
#print axioms Mod6Statements.Design.flat_weakOR_half_sharp
#print axioms Mod6Statements.Design.cubic_flat_weight_sharp
#print axioms Mod6Statements.Design.cubic_flat_origin_sharp
#print axioms Mod6Statements.Design.cubic_flat_weakOR_sharp
#print axioms Mod6Statements.Design.quartic_flat_weight_sharp
#print axioms Mod6Statements.Design.quartic_flat_origin_sharp
#print axioms Mod6Statements.Design.quartic_flat_weakOR_sharp
#print axioms Mod6Statements.Design.cubic_flat_add_optimal
#print axioms Mod6Statements.Design.quartic_flat_add_optimal
#print axioms Mod6Statements.Design.cubic_layer_lp_saturates
#print axioms Mod6Statements.Design.quartic_layer_lp_saturates
#print axioms Mod6Statements.cubic_originDegree_flat_sharp
#print axioms Mod6Statements.quartic_originDegree_flat_sharp
#print axioms Mod6Statements.flat_originDegree_half_sharp
#print axioms Mod6Statements.cubic_or_flat_eq
#print axioms Mod6Statements.quartic_or_flat_eq
/-! Polar rank 2. `orTwo` has exact gate degree `orTwoDeg`, and that degree
exceeds `gateBudget` exactly on the bad column class. The hot witness is
costly at every multiple of four. Span-shape derivatives, and linear ones,
feed `gated_weakOR`. -/
#print axioms Mod6Statements.Design.orTwo_gate
#print axioms Mod6Statements.Design.orTwo_degree_ge
#print axioms Mod6Statements.Design.orTwo_within_budget
#print axioms Mod6Statements.Design.orTwo_exceeds_budget
#print axioms Mod6Statements.Design.orTwo_gate_iff
#print axioms Mod6Statements.Design.orTwo_not_multiple
#print axioms Mod6Statements.Design.linearForm_gate
#print axioms Mod6Statements.Design.mulForm_gate
#print axioms Mod6Statements.Design.affineMul_gate
#print axioms Mod6Statements.Design.spanQuad_gate
#print axioms Mod6Statements.Design.added_parity_orTwo_gate
#print axioms Mod6Statements.Design.span_rank_two_weakOR
#print axioms Mod6Statements.Design.orTwo_polar_rank
#print axioms Mod6Statements.Design.hot_orTwo_degree

-- PinnedWitt
#print axioms Mod6Statements.Design.quotient_forms
#print axioms Mod6Statements.Design.pin_isotropic
#print axioms Mod6Statements.Design.pinned_deriv_forms
#print axioms Mod6Statements.Design.pinned_two_gate
#print axioms Mod6Statements.Design.pinned_four_gate
#print axioms Mod6Statements.Design.pinned_separator
#print axioms Mod6Statements.Design.polar_rank_two_weakOR
#print axioms Mod6Statements.Design.polar_rank_four_off_four

-- PolarRankTwoComplete
#print axioms Mod6Statements.Design.gate_on_kernel
#print axioms Mod6Statements.Design.one_product_off_four
#print axioms Mod6Statements.Design.polar_rank_two_gate
#print axioms Mod6Statements.Design.three_forms_large_residue
#print axioms Mod6Statements.Design.polar_rank_four_gate
#print axioms Mod6Statements.Design.two_products_large_residue
#print axioms Mod6Statements.Design.pin_product
#print axioms Mod6Statements.Design.two_products_zero_unit
#print axioms Mod6Statements.Design.two_products_remaining
#print axioms Mod6Statements.Design.polarRank_pullback
#print axioms Mod6Statements.Design.eval_padFirst
#print axioms Mod6Statements.Design.polar_rank_four_weakOR

-- FourParity
#print axioms Mod6Statements.Design.FourParity.tail_small
#print axioms Mod6Statements.Design.FourParity.bad_card
#print axioms Mod6Statements.Design.FourParity.shift_exists
#print axioms Mod6Statements.Design.FourParity.hit_small
#print axioms Mod6Statements.Design.FourParity.char_cancel
#print axioms Mod6Statements.Design.FourParity.gate_from_rows
#print axioms Mod6Statements.Design.FourParity.fiber_sum
#print axioms Mod6Statements.Design.FourParity.split_fibers
#print axioms Mod6Statements.Design.FourParity.shifted_piece
#print axioms Mod6Statements.Design.FourParity.piece_count
#print axioms Mod6Statements.Design.FourParity.four_parity_gate

-- PolarRankSix
#print axioms Mod6Statements.Design.six_kernel
#print axioms Mod6Statements.Design.pinned_six_gate
#print axioms Mod6Statements.Design.six_pinned_separator
#print axioms Mod6Statements.Design.kernel_capacity
#print axioms Mod6Statements.Design.active_derivative_one
#print axioms Mod6Statements.Design.zero_capacity
#print axioms Mod6Statements.Design.repivot_zero
#print axioms Mod6Statements.Design.repivot_cases
#print axioms Mod6Statements.Design.value_on_fiber
#print axioms Mod6Statements.Design.zero_fiber_capacity
#print axioms Mod6Statements.Design.six_zero_bits
#print axioms Mod6Statements.Design.hit_large_fiber
#print axioms Mod6Statements.Design.fiber_cover
#print axioms Mod6Statements.Design.six_fiber_bound
#print axioms Mod6Statements.Design.six_density_separator
#print axioms Mod6Statements.Design.polar_rank_six_weakOR
#print axioms Mod6Statements.Design.polar_rank_six_density_weakOR

-- MultiParity
#print axioms Mod6Statements.Design.MultiParity.tail_small
#print axioms Mod6Statements.Design.MultiParity.five_shift
#print axioms Mod6Statements.Design.MultiParity.parity_gate_of_shift
#print axioms Mod6Statements.Design.MultiParity.half_shift
#print axioms Mod6Statements.Design.MultiParity.multi_parity_gate
#print axioms Mod6Statements.Design.MultiParity.multi_parity_spec
#print axioms Mod6Statements.Design.MultiParity.five_parity_gate
#print axioms Mod6Statements.Design.MultiParity.five_parity_spec

-- PolarRankGeneral
#print axioms Mod6Statements.Design.RankLadder.kernel_capacity
#print axioms Mod6Statements.Design.RankLadder.zero_capacity
#print axioms Mod6Statements.Design.RankLadder.zero_fiber_capacity
#print axioms Mod6Statements.Design.RankLadder.zero_bits_bound
#print axioms Mod6Statements.Design.RankLadder.fiber_bound
#print axioms Mod6Statements.Design.RankLadder.density_separator
#print axioms Mod6Statements.Design.RankLadder.pinned_gate
#print axioms Mod6Statements.Design.RankLadder.pinned_separator
#print axioms Mod6Statements.Design.RankLadder.polar_rank_general_weakOR
#print axioms Mod6Statements.Design.RankLadder.polar_rank_general_density_weakOR
#print axioms Mod6Statements.Design.RankLadder.polar_rank_general_beats_eight

-- PolarRankEight
#print axioms Mod6Statements.Design.polar_rank_eight_weakOR
#print axioms Mod6Statements.Design.polar_rank_eight_density_weakOR
#print axioms Mod6Statements.Design.polar_rank_eight_beats_eight
/-! Cubic flat weight does not improve by reweighting. Zero columns and one
derivative gate of degree `gateBudget + 1` do beat `28/5`. -/
#print axioms Mod6Statements.Design.cubic_flat_zero_column
#print axioms Mod6Statements.Design.cubic_flat_zero_column_weakOR
#print axioms Mod6Statements.Design.zero_column_ratio_lt
#print axioms Mod6Statements.Design.separator_degree_of_one_gate
#print axioms Mod6Statements.Design.quarter_of_succ_gate
#print axioms Mod6Statements.Design.orTwo_active_quarter
#print axioms Mod6Statements.Design.one_gate_weakOR
#print axioms Mod6Statements.Design.gate_fraction_beats_flat
#print axioms Mod6Statements.Design.quarter_strictly_beats_flat
#print axioms Mod6Statements.Design.quarter_implies_flat
#print axioms Mod6Statements.Design.flat_ray_identity
#print axioms Mod6Statements.Design.layer_point_blocks_steeper
#print axioms Mod6Statements.Design.cubic_reweight_saturates
/-! Class-adapted shift gain. Foldable repeated columns have degree `d`
independent of multiplicity. Hot codimension-6 classes sit at most 5 below
the four-parity ceiling `(N+5)/2`. -/
#print axioms Mod6Statements.Design.support_gate
#print axioms Mod6Statements.Design.fold_repeated_gate
#print axioms Mod6Statements.Design.active_gate_weakOR
#print axioms Mod6Statements.Design.fold_repeated_weakOR
#print axioms Mod6Statements.Design.polar_rank_six_gate
#print axioms Mod6Statements.Design.hot_fiber_gain_le
/-! The Codex repeated-column witness is hot, so the fold does not apply,
and its core-zero face is parity. -/
#print axioms Mod6Statements.Design.q0_zero
#print axioms Mod6Statements.Design.q0_witnessV
#print axioms Mod6Statements.Design.witnessQ_origin
#print axioms Mod6Statements.Design.witness_face_parity
#print axioms Mod6Statements.Design.witness_not_fold

-- TwistCorrelation
#print axioms Mod6Statements.Design.Twist.lin_diff
#print axioms Mod6Statements.Design.Twist.some_char
#print axioms Mod6Statements.Design.Twist.parity_cost
#print axioms Mod6Statements.Design.Twist.difference_gate
#print axioms Mod6Statements.Design.Twist.linear_distance
#print axioms Mod6Statements.Design.Twist.diameter
#print axioms Mod6Statements.Design.Twist.exceptional_card
#print axioms Mod6Statements.Design.Twist.weighted_ball
#print axioms Mod6Statements.Design.Twist.exceptional_volume
#print axioms Mod6Statements.Design.Twist.permute_low
#print axioms Mod6Statements.Design.Twist.permute_sep
#print axioms Mod6Statements.Design.Twist.permutation_weakOR
#print axioms Mod6Statements.Design.Twist.corr_low
#print axioms Mod6Statements.Design.Twist.corr_transform
#print axioms Mod6Statements.Design.Twist.corr_nonzero
#print axioms Mod6Statements.Design.Twist.corr_detects
#print axioms Mod6Statements.Design.Twist.many_directions
#print axioms Mod6Statements.Design.Twist.separator_directions
#print axioms Mod6Statements.Design.Twist.detected_polar
#print axioms Mod6Statements.Design.Twist.quadratic_gate_directions
#print axioms Mod6Statements.Design.Twist.polar_fiber
#print axioms Mod6Statements.Design.Twist.quadratic_gate_volume
#print axioms Mod6Statements.Design.Twist.quadratic_gate_rank
#print axioms Mod6Statements.Design.Twist.quadratic_distance
#print axioms Mod6Statements.Design.Twist.quadratic_permutation_weakOR

-- LayerCorrelation
#print axioms Mod6Statements.Design.Layer.lucas_filter
#print axioms Mod6Statements.Design.Layer.mask_low
#print axioms Mod6Statements.Design.Layer.dual_origin
#print axioms Mod6Statements.Design.Layer.dual_support
#print axioms Mod6Statements.Design.Layer.dual_moments
#print axioms Mod6Statements.Design.Layer.excludes_separator
#print axioms Mod6Statements.Design.Layer.weakOR_bound

-- ActiveSlice
#print axioms Mod6Statements.Design.Slice.proj_eq
#print axioms Mod6Statements.Design.Slice.difference_low
#print axioms Mod6Statements.Design.Slice.overlap
#print axioms Mod6Statements.Design.Slice.active_descent
#print axioms Mod6Statements.Design.Slice.parallel_lower
#print axioms Mod6Statements.Design.Slice.blocks_exist
#print axioms Mod6Statements.Design.Slice.Blocks.iA
#print axioms Mod6Statements.Design.Slice.Blocks.iB
#print axioms Mod6Statements.Design.Slice.Blocks.binary_eval
#print axioms Mod6Statements.Design.Slice.Blocks.pick_low
#print axioms Mod6Statements.Design.Slice.Blocks.pick_bool
#print axioms Mod6Statements.Design.Slice.Blocks.pick_zero
#print axioms Mod6Statements.Design.Slice.Blocks.pick_sep
#print axioms Mod6Statements.Design.Slice.Blocks.off_A
#print axioms Mod6Statements.Design.Slice.Blocks.off_i
#print axioms Mod6Statements.Design.Slice.Blocks.axis_zero
#print axioms Mod6Statements.Design.Slice.Blocks.opposite_out
#print axioms Mod6Statements.Design.Slice.Blocks.opposite_zero
#print axioms Mod6Statements.Design.Slice.Blocks.minimum
#print axioms Mod6Statements.Design.Slice.Blocks.pivot_active
#print axioms Mod6Statements.Design.Slice.Blocks.pivot_derivative
#print axioms Mod6Statements.Design.Slice.Blocks.partner
#print axioms Mod6Statements.Design.Slice.Blocks.binary_top
#print axioms Mod6Statements.Design.Slice.Blocks.partner_top
#print axioms Mod6Statements.Design.Slice.sharp_unit
/-! Unconditional square-root degree for every normalized binary polynomial.
No polar-rank hypothesis: Chevalley–Warning on disjoint chunks, then
derivative reduction down to a quadratic. -/
#print axioms Mod6Statements.f2_chevalley_nonzero
#print axioms Mod6Statements.quad_disjoint_zero_subcube
#print axioms Mod6Statements.disjoint_zero_subcube_o_ge
#print axioms Mod6Statements.quad_o_sqrt_lower
#print axioms Mod6Statements.deriv_separator_reduction
#print axioms Mod6Statements.cubic_o_sqrt_lower
#print axioms Mod6Statements.cubic_weakOR_sqrt_lower
#print axioms Mod6Statements.poly_o_sqrt_lower
#print axioms Mod6Statements.poly_weakOR_sqrt_lower

/-! AnalyticPadding -/
#print axioms Mod6Statements.Design.Analytic.raise
#print axioms Mod6Statements.Design.Analytic.weaken
#print axioms Mod6Statements.Design.Analytic.vanish_deg
#print axioms Mod6Statements.Design.Analytic.toggle
#print axioms Mod6Statements.Design.Analytic.exceptional_card
#print axioms Mod6Statements.Design.Analytic.scaled_exceptional
#print axioms Mod6Statements.Design.Analytic.cancel
#print axioms Mod6Statements.Design.Analytic.completion_mass
#print axioms Mod6Statements.Design.Analytic.preserve_separator
#print axioms Mod6Statements.Design.Analytic.analytic_padding
#print axioms Mod6Statements.Design.Analytic.restrict_cpoly
#print axioms Mod6Statements.Design.Analytic.period_pair
#print axioms Mod6Statements.Design.Analytic.high_rank_period
#print axioms Mod6Statements.Design.Analytic.contraction_add
#print axioms Mod6Statements.Design.Analytic.phase_split
#print axioms Mod6Statements.Design.Analytic.mass_eq_radical
#print axioms Mod6Statements.Design.Analytic.exact_degree
#print axioms Mod6Statements.Design.Analytic.normalized
#print axioms Mod6Statements.Design.Analytic.high_rank_support
#print axioms Mod6Statements.Design.Analytic.example_863

/-! BinaryIndicatorRank -/
#print axioms Mod6Statements.Design.BinaryIndicator.shift_deg
#print axioms Mod6Statements.Design.BinaryIndicator.product_deg
#print axioms Mod6Statements.Design.BinaryIndicator.col_mem
#print axioms Mod6Statements.Design.BinaryIndicator.point_self
#print axioms Mod6Statements.Design.BinaryIndicator.rank_step
#print axioms Mod6Statements.Design.BinaryIndicator.rank_pos
#print axioms Mod6Statements.Design.BinaryIndicator.rank_of_degree
#print axioms Mod6Statements.Design.BinaryIndicator.degree_obstruction
#print axioms Mod6Statements.Design.BinaryIndicator.indicator_rank
#print axioms Mod6Statements.Design.BinaryIndicator.rank_even

/-! General `H₃` coset-collapse obstruction. -/
#print axioms Mod6Statements.orbit_divisibility_vanishing
#print axioms Mod6Statements.order_three_orbitCount_modEq_fixed
#print axioms Mod6Statements.order_three_dvd_orbitCount_of_no_fixed
#print axioms Mod6Statements.order_three_free_not_fixed_of_not_dvd_card
#print axioms Mod6Statements.order_three_dvd_orbitCount_of_free_not_dvd_card
#print axioms Mod6Statements.order_three_fixed_triples_eq_free_orbits
#print axioms Mod6Statements.order_three_fixed_triples_card
#print axioms Mod6Statements.order_three_dvd_degree_three_orbitCount
#print axioms Mod6Statements.forced_q_equation
#print axioms Mod6Statements.h3_certificate_inconsistency
#print axioms Mod6Statements.h3_no_certificate_of_pair
#print axioms Mod6Statements.bbr5_weakORPair
#print axioms Mod6Statements.bbr5q_groupInvariant
#print axioms Mod6Statements.bbr5F_groupInvariant
#print axioms Mod6Statements.bbr5_forced_equations_consistent
#print axioms Mod6Statements.bbr5_h3_nonexclusion
#print axioms Mod6Statements.c3_fin6_degree_one_unsat
#print axioms Mod6Statements.CodeWeight.theoremA
#print axioms Mod6Statements.CodeWeight.theoremA_sparse
#print axioms Mod6Statements.CodeWeight.charComb_delta_card
#print axioms Mod6Statements.CodeWeight.codeWeight_subspace_bound
#print axioms Mod6Statements.CodeWeight.codeWeight_cohenTal
#print axioms Mod6Statements.CodeWeight.pow_two_sharp
#print axioms Mod6Statements.CodeWeight.lower_k_zero
#print axioms Mod6Statements.CodeWeight.lower_k_le_one
#print axioms Mod6Statements.CodeWeight.lower_k_le_two
#print axioms Mod6Statements.CodeWeight.lower_k_le_two_explicit
#print axioms Mod6Statements.CodeWeight.exists_triplyEven
#print axioms Mod6Statements.CodeWeight.lower_k_le_three
#print axioms Mod6Statements.CodeWeight.lower_k_le_three_explicit
#print axioms Mod6Statements.CutWeakOR.colCode_polys
#print axioms Mod6Statements.CutWeakOR.colCode_weakORPair
#print axioms Mod6Statements.CutWeakOR.colCode_card_le_two_pow
#print axioms Mod6Statements.CutWeakOR.colCode_card_le_three_pow
#print axioms Mod6Statements.CutWeakOR.colCode_card_le_k_one
#print axioms Mod6Statements.CutWeakOR.cut_weakORPair
#print axioms Mod6Statements.CutWeakOR.cut_card_le_of_r_zero
#print axioms Mod6Statements.CutWeakOR.cut_card_le_of_k_zero
#print axioms Mod6Statements.CutWeakOR.cut_card_le_k_one
#print axioms Mod6Statements.CutWeakOR.cut_witness_six
#print axioms Mod6Statements.CutWeakOR.cut_exact_three
#print axioms Mod6Statements.CutM6Exact.cut_m6_card_le_seven
#print axioms Mod6Statements.CutM6Exact.cut_m6_max_eq_seven
#print axioms Mod6Statements.CutM6Exact.qLinear_deg2_card_le_seven
#print axioms Mod6Statements.CutWeakOR.cut_card_le_blocks
#print axioms Mod6Statements.CutWeakOR.greedy_blocks
#print axioms Mod6Statements.CutWeakOR.colWeight_blockCols
#print axioms Mod6Statements.CutWeakOR.colCode_card_lt_B
#print axioms Mod6Statements.CutWeakOR.colCode_card_lt_A
#print axioms Mod6Statements.CutWeakOR.colCode_card_lt_B'
#print axioms Mod6Statements.CutWeakOR.colCode_card_lt_A'
#print axioms Mod6Statements.CutWeakOR.colCode_poly_cap
#print axioms Mod6Statements.CutWeakOR.colCode_two_sqrt_cap
#print axioms Mod6Statements.CutWeakOR.cut_sqrt_cap
#print axioms Mod6Statements.CutWeakOR.cut_poly_cap
#print axioms Mod6Statements.CodeWeight.codeWeight_dupCols
#print axioms Mod6Statements.CodeWeight.dupCols_avoids_double
#print axioms Mod6Statements.CodeWeight.dupCols_avoids_succ_two_pow

/-! BlockCap: interchangeable-block caps for origin separators and weak-OR pairs. -/
#print axioms Mod6Statements.BlockCap.no_affine_originSep_two_mul
#print axioms Mod6Statements.BlockCap.block_card_le
#print axioms Mod6Statements.BlockCap.block_card_le_sharp
#print axioms Mod6Statements.BlockCap.block_card_le_actual
#print axioms Mod6Statements.BlockCap.weakOR_block_card_le
#print axioms Mod6Statements.BlockCap.weakOR_block_card_le_sharp
#print axioms Mod6Statements.BlockCap.weakOR_block_card_le_actual

/-! Olson linear norm-form cap for mod-6 weak-OR pairs. -/
#print axioms Mod6Statements.NormFormCap.olson_zmod3
#print axioms Mod6Statements.NormFormCap.exists_disjoint_zerosums
#print axioms Mod6Statements.NormFormCap.no_weakORPair_of_disjoint_zerosums
#print axioms Mod6Statements.NormFormCap.normForm_weakOR_card_le
#print axioms Mod6Statements.NormFormCap.normForm_weakOR_card_le_explicit
#print axioms Mod6Statements.NormFormCap.normForm_weakOR_card_le_d3
#print axioms Mod6Statements.NormFormCap.no_normForm_weakOR_d3_N28
#print axioms Mod6Statements.NormFormCap.twoBlock_weakORPair
#print axioms Mod6Statements.NormFormCap.twoBlock_witness_ten

/-! Exact `d = 3` symmetric boundary: witness at `N = 27`, both sides killed at `N = 28`. -/
#print axioms Mod6Statements.eval_e1e2e3
#print axioms Mod6Statements.eval_twoE2PlusE3
#print axioms Mod6Statements.two_e2_plus_e3_weight_eq_zero_iff
#print axioms Mod6Statements.deg3_sym_witness_27
#print axioms Mod6Statements.twoE2PlusE3_no_weakORPair_N28
#print axioms Mod6Statements.e1e2e3_no_weakORPair_N28
#print axioms Mod6Statements.symF28_no_weakORPair
#print axioms Mod6Statements.symQ28_no_weakORPair

/-! Glued-flat and `Δ`-chain weak-OR obstruction. -/
#print axioms Mod6Statements.sum_eval_affineFlat_eq_zero
#print axioms Mod6Statements.sum_eval_affineFlat_image_eq_zero
#print axioms Mod6Statements.no_weakORPair_of_dualCodeword
#print axioms Mod6Statements.no_weakORPair_of_flatDeltaChain
#print axioms Mod6Statements.no_weakORPair_of_gluedFlats
#print axioms Mod6Statements.no_weakORPair_of_lineGluedFlats
#print axioms Mod6Statements.no_weakORPair_of_pointGluedFlats
#print axioms Mod6Statements.lineGlued_card
#print axioms Mod6Statements.pointGlued_card
#print axioms Mod6Statements.no_weakORPair_of_lineGluedFlats_a2
#print axioms Mod6Statements.no_weakORPair_of_pointGluedFlats_a2

/-! Quadratic-inner isotropic block-cube obstruction and the sharp `d = 2`
linear norm-form cap. -/
#print axioms Mod6Statements.QuadraticNormCap.crossTerm
#print axioms Mod6Statements.QuadraticNormCap.eval_biUnion_eq_zero_of_isotropic
#print axioms Mod6Statements.QuadraticNormCap.quadNormPoly
#print axioms Mod6Statements.QuadraticNormCap.eval_quadNormPoly
#print axioms Mod6Statements.QuadraticNormCap.quadNorm_no_weakORPair_of_isotropic_blocks
#print axioms Mod6Statements.QuadraticNormCap.quadNorm_no_weakORPair_of_five_isotropic_blocks
#print axioms Mod6Statements.QuadraticNormCap.exists_three_disjoint_zerosums_zmod3_sq
#print axioms Mod6Statements.QuadraticNormCap.normForm_weakOR_card_le_d2_sharp
#print axioms Mod6Statements.QuadraticNormCap.no_normForm_weakOR_d2_N11
#print axioms Mod6Statements.QuadraticNormCap.normForm_weakOR_fin_card_le_d2_sharp

/-! Linear-rank weak-OR caps: `F₂` kernel flats, general `F₃` Olson
factorization, determinant/Pfaffian corollaries, and the sharp `d = 2`
rank-1 bound `N ≤ 8`. -/
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_of_zero_subspace
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_of_f2Linear
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_of_f2Linear_bool
#print axioms Mod6Statements.LinearRankCap.f2Linear_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_of_f3Linear
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_of_f3Linear_bool
#print axioms Mod6Statements.LinearRankCap.f3Linear_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_of_f3Linear_fintype
#print axioms Mod6Statements.LinearRankCap.f3Linear_fintype_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.detF3_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.f2Matrix_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.detF2_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.skewF3_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.skewF2_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.f2Linear_fintype_weakOR_card_le
#print axioms Mod6Statements.LinearRankCap.f3Linear_weakOR_card_le_d2_rank1
#print axioms Mod6Statements.LinearRankCap.no_weakORPair_d2_rank1_N9

/-! Local rigidity of the symmetric `d = 3` seed at `N = 28`. -/
#print axioms Mod6Statements.Deg3LocalRigidity.no_weakORPair_of_qFlips_empty
#print axioms Mod6Statements.Deg3LocalRigidity.no_weakORPair_of_fFlips_empty
#print axioms Mod6Statements.Deg3LocalRigidity.flipCount_ge_25_of_weakORPair
#print axioms Mod6Statements.Deg3LocalRigidity.no_weakORPair_near_sym_24
#print axioms Mod6Statements.Deg3LocalRigidity.interpolation_fin25
#print axioms Mod6Statements.Deg3LocalRigidity.eval_deltaQ_even_eq_pair_parity
#print axioms Mod6Statements.Deg3LocalRigidity.residualEdges_eq_oddTriplesThrough
#print axioms Mod6Statements.Deg3LocalRigidity.changedPairs_add_oddTriples_le_flipCount
#print axioms Mod6Statements.Deg3LocalRigidity.card_heavy_triples_le_choose

/-! `(d+1)`-cube Möbius / Turán covering obstruction. -/
#print axioms Mod6Statements.SubcubeCovering.sum_eval_Subcube_eq_zero
#print axioms Mod6Statements.SubcubeCovering.sum_eval_SubcubeNonzero_eq_zero
#print axioms Mod6Statements.SubcubeCovering.exists_eval_b_ne_zero_on_Subcube
#print axioms Mod6Statements.SubcubeCovering.exists_monomial_subset
#print axioms Mod6Statements.SubcubeCovering.homogeneous_support_mul_card_ge_choose
#print axioms Mod6Statements.SubcubeCovering.homogeneous_support_succ_mul_card_ge_choose
#print axioms Mod6Statements.SubcubeCovering.d4_N37_homogeneous_support_card_ge

/-! Two-block non-symmetric weak-OR records at degrees 6, 7 and 8. -/
#print axioms Mod6Statements.exists_weakORPair_d6_n66
#print axioms Mod6Statements.exists_weakORPair_d7_n77
#print axioms Mod6Statements.exists_weakORPair_d8_n84
#print axioms Mod6Statements.TwoBlock.twoBlock6_weakORPair
#print axioms Mod6Statements.TwoBlock.twoBlock7_weakORPair
#print axioms Mod6Statements.TwoBlock.twoBlock8_weakORPair
#print axioms Mod6Statements.TwoBlock.eval_blockElem
#print axioms Mod6Statements.TwoBlock.eval_blockElem_empty
#print axioms Mod6Statements.TwoBlock.blockElem_totalDegree_le

-- Origin separators and positive cubic directions
#print axioms Mod6Statements.OriginSeparator.of_weakOR
#print axioms Mod6Statements.OriginSeparator.Certificate.excludes
#print axioms Mod6Statements.OriginSeparator.Certificate.no_partner
#print axioms Mod6Statements.OriginSeparator.no_separator_iff
#print axioms Mod6Statements.OriginSeparator.no_binary_partner
#print axioms Mod6Statements.OriginSeparator.no_binary_partner_of_odd
#print axioms Mod6Statements.CoupledEquiv.lt_originDegree_iff_certificate
#print axioms Mod6Statements.OriginSeparator.Certificate.cover_bound
#print axioms Mod6Statements.Design.PolarPlane.plane_bound
#print axioms Mod6Statements.Design.PolarPlane.high_direction
#print axioms Mod6Statements.Design.PolarPlane.rank_four_origin
#print axioms Mod6Statements.Design.PolarPlane.certificate28
#print axioms Mod6Statements.Design.PolarPlane.rank_four_weakOR
#print axioms Mod6Statements.e1e2e3_separator_degree_ge_seven
#print axioms Mod6Statements.e1e2e3_originDegree_ge_seven
#print axioms Mod6Statements.e1e2e3_originDegree_gt_six
#print axioms Mod6Statements.e1e2e3_certificate28

-- Recursive F3 gluing and active-shift separator vanishing
#print axioms Mod6Statements.OriginSeparator.Annihilates.add
#print axioms Mod6Statements.OriginSeparator.Annihilates.smul
#print axioms Mod6Statements.OriginSeparator.Certificate.combination
#print axioms Mod6Statements.OriginSeparator.f2_even_card_not_f3_mass
#print axioms Mod6Statements.OriginSeparator.bpEval_shiftSeparator_origin
#print axioms Mod6Statements.OriginSeparator.shiftSeparator_origin_eq_zero_of_vanishing
#print axioms Mod6Statements.OriginSeparator.shiftSeparator_not_f3Sep_of_vanishing
#print axioms Mod6Statements.shift_separator_of_nonzero
#print axioms Mod6Statements.hard_shift_vanishes
#print axioms Mod6Statements.disjoint_vanishing_subcube_degree_ge
#print axioms Mod6Statements.separator_degree_ge_of_forced_cube

-- Exact active-shift reduction and the one-step derivative gap
#print axioms Mod6Statements.originSep_of_f3Sep
#print axioms Mod6Statements.originSep_support_positive
#print axioms Mod6Statements.twoK_product_not_separator
#print axioms Mod6Statements.active_shift_reduction
#print axioms Mod6Statements.active_shift_originDegree_le
#print axioms Mod6Statements.hard_shift_forces_vanishing
#print axioms Mod6Statements.hard_shift_originDegree
#print axioms Mod6Statements.rm_reducing_shifts
#print axioms Mod6Statements.polarRank_ge_five_iff_ge_six
#print axioms Mod6Statements.cheap_separator_has_rank_six

-- Unrestricted derivative origin degree at N=28
#print axioms Mod6Statements.e1e2e3_weightTwo_deriv_separator_degree_ge_fourteen
#print axioms Mod6Statements.e1e2e3_weightTwo_deriv_originDegree_ge_fourteen
#print axioms Mod6Statements.e1e2e3_weightTwo_deriv_originDegree_gt_thirteen
#print axioms Mod6Statements.e1e2e3_weightTwo_deriv_certificate28
#print axioms Mod6Statements.e1e2e3_unrestricted_hardShift_nonempty_N28

-- Coefficient-correlation combiner
#print axioms Mod6Statements.corrComb_vanishes_on_q
#print axioms Mod6Statements.corrComb_f3Sep_of_q
#print axioms Mod6Statements.shiftSeparator_vanishes_on_deriv
#print axioms Mod6Statements.corrComb_vanishes_on_common_deriv
#print axioms Mod6Statements.corrComb_f3Sep_of_common_deriv
#print axioms Mod6Statements.corrComb_vanishes_on_deriv_inter
#print axioms Mod6Statements.corrComb_degree_drop_separator
#print axioms Mod6Statements.corrComb_degree_drop_separator_q
#print axioms Mod6Statements.bpFlip_coeff_of_mem
#print axioms Mod6Statements.separator_mod3_identity

-- Exact derivative crossing at N = 28
#print axioms Mod6Statements.DerivativeCrossing.base_degree
#print axioms Mod6Statements.DerivativeCrossing.multiplier
#print axioms Mod6Statements.DerivativeCrossing.separator_ge_sixteen
#print axioms Mod6Statements.DerivativeCrossing.positive_and_hard
#print axioms Mod6Statements.DerivativeCrossing.forced_vanishing
#print axioms Mod6Statements.DerivativeCrossing.perturbed_hard

-- Hard shifts from quadratic restrictions and extensions
#print axioms Mod6Statements.QuadraticRestriction.separator_iff
#print axioms Mod6Statements.QuadraticRestriction.Cover.moments
#print axioms Mod6Statements.QuadraticRestriction.Cover.lower
#print axioms Mod6Statements.QuadraticRestriction.crossing
#print axioms Mod6Statements.QuadraticRestriction.hyperplane
#print axioms Mod6Statements.QuadraticRestriction.kernel_cover
#print axioms Mod6Statements.QuadraticRestriction.tail_sizes
#print axioms Mod6Statements.QuadraticRestriction.linear_pullback
#print axioms Mod6Statements.QuadraticRestriction.two_forms
#print axioms Mod6Statements.QuadraticRestriction.three_forms
#print axioms Mod6Statements.QuadraticRestriction.Extension.coordinate
#print axioms Mod6Statements.QuadraticRestriction.Extension.dense
#print axioms Mod6Statements.QuadraticRestriction.Extension.cover28
#print axioms Mod6Statements.QuadraticRestriction.hyperplane_agreement28
#print axioms Mod6Statements.QuadraticRestriction.face_exact28
#print axioms Mod6Statements.QuadraticRestriction.Cover.no_partner28

-- Common separator for the enlarged zero sets at N = 28
#print axioms Mod6Statements.EnlargedSeparatorN28.union_iff
#print axioms Mod6Statements.EnlargedSeparatorN28.shared_separator
#print axioms Mod6Statements.EnlargedSeparatorN28.shared_intrinsic
#print axioms Mod6Statements.EnlargedSeparatorN28.sym_exact
#print axioms Mod6Statements.EnlargedSeparatorN28.pert_exact
#print axioms Mod6Statements.EnlargedSeparatorN28.union_exact
#print axioms Mod6Statements.EnlargedSeparatorN28.no_pointed_dual

-- Trace cubics and the unrestricted hard-shift threshold
#print axioms Mod6Statements.originDegree_le_arity
#print axioms Mod6Statements.derivative_separator_of_threshold_gt
#print axioms Mod6Statements.not_hard_shift_of_arity_lt
#print axioms Mod6Statements.trace7m8_cubic_term
#print axioms Mod6Statements.trace3m8_no_cubic
#print axioms Mod6Statements.trace7m8_separator_degree_ge_four
#print axioms Mod6Statements.trace7m8_originDegree_ge_four
#print axioms Mod6Statements.trace7m8_originDegree_gt_three
#print axioms Mod6Statements.trace7m8_certificate
#print axioms Mod6Statements.trace3m8_origin_ge_two

-- Wave 24F universal design ceilings versus Tardos-Barrington
#print axioms Mod6Statements.Wave24f.tb_sum_eq
#print axioms Mod6Statements.Wave24f.tbThreshold_eq_paper
#print axioms Mod6Statements.Wave24f.designCeiling_lt_tbThreshold
#print axioms Mod6Statements.Wave24f.weakOR_design_ceiling
#print axioms Mod6Statements.Wave24f.weakOR_lt_tbThreshold
#print axioms Mod6Statements.Wave24f.universal_dual
#print axioms Mod6Statements.Wave24f.quadratic_partner_ceiling

-- Wave 24G flat-weight ceiling below the design bound
#print axioms Mod6Statements.Wave24g.flatNumerator_lt_design
#print axioms Mod6Statements.Wave24g.weakOR_flat_numerator
#print axioms Mod6Statements.Wave24g.weakOR_flat_ceiling
#print axioms Mod6Statements.Wave24g.flatCeiling_lt_designCeiling
#print axioms Mod6Statements.Wave24g.weakOR_lt_designCeiling
#print axioms Mod6Statements.Wave24g.flatCeiling_two
#print axioms Mod6Statements.Wave24g.flatCeiling_three
#print axioms Mod6Statements.Wave24g.flatCeiling_four

-- Z/6Z matching-vector records
#print axioms Mod6Statements.MatchingVectorsZ6.exists_mv_m6_M116
#print axioms Mod6Statements.MatchingVectorsZ6.exists_mv_m16_M6188

-- Flat-weight universal weak-OR ceiling
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_mul_le
#print axioms Mod6Statements.FlatWeakORCeiling.rhs_lt_A_mul_design
#print axioms Mod6Statements.FlatWeakORCeiling.rhs_lt_designCeiling
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_lt_design
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_le_div
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_d2_le_fourteen
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_d3_le_thirtysix
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_d4_le_ninetyone
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_d6_le_521
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_d7_le_1206
#print axioms Mod6Statements.FlatWeakORCeiling.weakOR_d8_le_2743
