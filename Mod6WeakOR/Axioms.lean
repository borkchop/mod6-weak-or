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

/-! Axiom check for the ten main theorems. Each should print exactly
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
