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
