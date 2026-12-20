import Mod6WeakOR.DerivativeBlockLower
import Mod6WeakOR.GluedCover

/-!
# F₃ gluing of dual measures and the active-shift separator

A recursive glued-flat measure is an `F₃`-linear combination of slice
measures. Overlaps add in `F₃` and may cancel. Even incidence over `F₂`
is a different constraint: an even support can still have nonzero mass
in `F₃`.

The derivative separator `P(x) P(x+a) (1 - x_i)` is nonzero at the origin
only when `P(a) ≠ 0`. An active shift with `q(a) = 1` is not enough.
-/

open Finset

namespace Mod6Statements.OriginSeparator

variable {N k : ℕ}

lemma moment_add {R : Type} [CommRing R] (μ ν : Cube N → R) (T : Finset (Fin N)) :
    (∑ x, (if T ⊆ bSupp x then μ x + ν x else 0)) =
      (∑ x, (if T ⊆ bSupp x then μ x else 0)) +
        ∑ x, (if T ⊆ bSupp x then ν x else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : T ⊆ bSupp x <;> simp [h]

lemma moment_smul {R : Type} [CommRing R] (c : R) (μ : Cube N → R) (T : Finset (Fin N)) :
    (∑ x, (if T ⊆ bSupp x then c * μ x else 0)) =
      c * ∑ x, (if T ⊆ bSupp x then μ x else 0) := by
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : T ⊆ bSupp x <;> simp [h]

/-- Sums of annihilating measures annihilate the same degrees. -/
theorem Annihilates.add {R : Type} [CommRing R] {μ ν : Cube N → R}
    (hμ : Annihilates μ k) (hν : Annihilates ν k) :
    Annihilates (fun x => μ x + ν x) k := by
  intro T hT
  rw [moment_add, hμ T hT, hν T hT, add_zero]

/-- Scalar multiples of annihilating measures annihilate the same degrees. -/
theorem Annihilates.smul {R : Type} [CommRing R] {μ : Cube N → R}
    (hμ : Annihilates μ k) (c : R) :
    Annihilates (fun x => c * μ x) k := by
  intro T hT
  rw [moment_smul, hμ T hT, mul_zero]

/-- An `F₃`-combination of two certificates is a certificate as soon as the
combined origin mass is nonzero and the combined support stays in `Z(q)`.
The coefficients are the only place where overlap is accounted for. -/
theorem Certificate.combination {a : ℕ} {q : Poly (ZMod 2) (Fin N) a}
    {μ ν : Cube N → ZMod 3} (hμ : Certificate q k μ) (hν : Certificate q k ν)
    (c d : ZMod 3)
    (horigin : c * μ 0 + d * ν 0 ≠ 0)
    (hsupport : ∀ x, c * μ x + d * ν x ≠ 0 → eval q (bSupp x) = 0) :
    Certificate q k (fun x => c * μ x + d * ν x) where
  origin := horigin
  support := hsupport
  moments := (hμ.moments.smul c).add (hν.moments.smul d)

/-- The nonzero point of the one-bit cube. -/
def oneBitPoint : Fin 1 → ZMod 2 := fun _ => 1

/-- Even `F₂`-cardinality does not impose the `F₃` mass constraint.
The two-point set `{0, e₀}` has even size, but the constant weight `1`
has mass `2 ≠ 0` in `F₃`. -/
theorem f2_even_card_not_f3_mass :
    Even (({0, oneBitPoint} : Finset (Cube 1)).card) ∧
      (∑ _x ∈ ({0, oneBitPoint} : Finset (Cube 1)), (1 : ZMod 3)) ≠ 0 := by
  constructor
  · decide
  · decide

/-- The active-shift product at the origin is `P(0) * P(a)`. -/
lemma bpEval_shiftSeparator_origin {K : ℕ} (P : BoolPoly N K)
    (a : Fin N → ZMod 2) (i : Fin N) :
    bpEval (shiftSeparator P a i) 0 = bpEval P 0 * bpEval P a := by
  rw [bpEval_shiftSeparator, bpEval_oneSubVar]
  simp

/-- If `P(a) = 0`, the derivative separator vanishes at the origin, even
when `a` is nonzero and `P(0) ≠ 0`. -/
theorem shiftSeparator_origin_eq_zero_of_vanishing {K : ℕ} (P : BoolPoly N K)
    (a : Fin N → ZMod 2) (i : Fin N) (ha : bpEval P a = 0) :
    bpEval (shiftSeparator P a i) 0 = 0 := by
  rw [bpEval_shiftSeparator_origin, ha, mul_zero]

/-- Consequently a vanishing active shift cannot supply the derivative
separator used by `deriv_separator_reduction`. -/
theorem shiftSeparator_not_f3Sep_of_vanishing {d K : ℕ}
    (P : BoolPoly N K) (a : Fin N → ZMod 2) (i : Fin N)
    (q : Poly (ZMod 2) (Fin N) d) (ha : bpEval P a = 0) :
    ¬ Mod6Statements.F3Sep (shiftSeparator P a i) q := by
  intro h
  exact h.1 (shiftSeparator_origin_eq_zero_of_vanishing P a i ha)

end Mod6Statements.OriginSeparator
