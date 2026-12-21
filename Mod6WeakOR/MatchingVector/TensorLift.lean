import Mod6WeakOR.MatchingVector.Basic

/-!
# CRT tensor-product lift

The naive Kronecker product of two `0`-diagonal matching-vector families is
not itself a matching-vector family: a mixed pair has inner product
`0 * b = 0`. The square gadget

`a² + b² + 3 a² b²`

vanishes on `ZMod 6` exactly when `a = b = 0`. Realising `a²` and `b²` by
Kronecker squares therefore lifts an `(m1, M1)` family and an `(m2, M2)`
family to a family of size `M1 * M2`.
-/

namespace Mod6WeakOR
namespace MatchingVector

/-- Dimension of the square-gadget lift. -/
def gadgetDim (m1 m2 : ℕ) : ℕ :=
  m1 * m1 + m2 * m2 + (m1 * m1) * (m2 * m2)

/-- The square gadget on inner-product residues. -/
def squareGadget (a b : ZMod 6) : ZMod 6 :=
  a * a + b * b + 3 * (a * a) * (b * b)

lemma squareGadget_eq_zero_iff (a b : ZMod 6) :
    squareGadget a b = 0 ↔ a = 0 ∧ b = 0 := by
  revert a b
  decide

/-- Square feature vector `u ⊗ u`. -/
def sqFeat {m : ℕ} (u : Fin m → ZMod 6) : Fin (m * m) → ZMod 6 :=
  kron u u

lemma ip_sqFeat {m : ℕ} (u v : Fin m → ZMod 6) :
    ip (sqFeat u) (sqFeat v) = ip u v * ip u v :=
  ip_kron u v u v

/-- `u`-side of the square-gadget lift. -/
def liftU {m1 m2 : ℕ} (u : Fin m1 → ZMod 6) (u' : Fin m2 → ZMod 6) :
    Fin (gadgetDim m1 m2) → ZMod 6 :=
  join3 (sqFeat u) (sqFeat u') (kron (sqFeat u) (sqFeat u'))

/-- `v`-side of the square-gadget lift. The tensor block is scaled by `3`. -/
def liftV {m1 m2 : ℕ} (v : Fin m1 → ZMod 6) (v' : Fin m2 → ZMod 6) :
    Fin (gadgetDim m1 m2) → ZMod 6 :=
  join3 (sqFeat v) (sqFeat v') (scale 3 (kron (sqFeat v) (sqFeat v')))

lemma ip_lift {m1 m2 : ℕ}
    (u v : Fin m1 → ZMod 6) (u' v' : Fin m2 → ZMod 6) :
    ip (liftU u u') (liftV v v') =
      squareGadget (ip u v) (ip u' v') := by
  unfold liftU liftV squareGadget gadgetDim
  rw [ip_join3, ip_sqFeat, ip_sqFeat, ip_scale_right, ip_kron, ip_sqFeat, ip_sqFeat]
  ring

/-- **General CRT tensor-product lift.**
Two `Z/6Z` matching-vector families of sizes `M1` and `M2` lift to a family
of size `M1 * M2`. The ambient dimension of this explicit lift is
`gadgetDim m1 m2`; CRT rank compression may then reduce the dimension to
`max r2 r3`. -/
def tensor_product_lift {m1 m2 M1 M2 : ℕ}
    (F : MVFamilyZ6 m1 M1) (G : MVFamilyZ6 m2 M2) :
    MVFamilyZ6 (gadgetDim m1 m2) (M1 * M2) where
  u := fun k =>
    let p := finProdFinEquiv.symm k
    liftU (F.u p.1) (G.u p.2)
  v := fun k =>
    let p := finProdFinEquiv.symm k
    liftV (F.v p.1) (G.v p.2)
  diag := by
    intro k
    simp only [ip_lift, F.diag, G.diag, squareGadget]
    decide
  off := by
    intro k l hkl
    simp only [ip_lift]
    intro hz
    have hz' := (squareGadget_eq_zero_iff _ _).1 hz
    have h1 : (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm l).1 :=
      (F.ip_eq_zero_iff _ _).1 hz'.1
    have h2 : (finProdFinEquiv.symm k).2 = (finProdFinEquiv.symm l).2 :=
      (G.ip_eq_zero_iff _ _).1 hz'.2
    apply hkl
    apply finProdFinEquiv.symm.injective
    exact Prod.ext h1 h2

/-- If families of sizes `87` and `196` exist, their lift has size `17052`. -/
theorem tensor_product_lift_blitz_size :
    87 * 196 = 17052 := by
  decide

end MatchingVector
end Mod6WeakOR
