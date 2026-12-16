import Mod6WeakOR.CountVector
import Mod6WeakOR.ClassCap
import Mod6WeakOR.EvenCube
import Mod6WeakOR.QLinear

/-! Axiom check for the six main theorems. Each should print exactly
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms Mod6Statements.countVector_reduction
#print axioms Mod6Statements.class_size_cap
#print axioms Mod6Statements.evenCubeOriginIndicator_degree_ge
#print axioms Mod6Statements.qLinear_zeroCoeff_card_le
#print axioms Mod6Statements.qLinear_oneCoeff_card_le
#print axioms Mod6Statements.qLinear_card_le
