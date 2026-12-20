import Mod6WeakOR.Deg3SymKill
import Mod6WeakOR.DerivativeBlockLower
import Mod6WeakOR.CoupledEquiv

/-!
# Origin degree of `e₁ + e₂ + e₃` at `N = 28`

Seven disjoint `4`-blocks give a zero cube of dimension `7`. Every
`F₃` origin separator therefore has degree at least `7`, so
`6 < originDegree (e₁ + e₂ + e₃)` and a degree-`≤ 6` dual certificate
exists. This is the concrete `N = 28` kill for that cubic. It does not
use polar rank.
-/

open Finset

namespace Mod6Statements

/-- Indicator vector of the `j`-th disjoint `4`-block in `Fin 28`. -/
def fourBlockVec (j : Fin 7) : Fin 28 → ZMod 2 :=
  fun i => if i ∈ QuadTwoSided.blockCoords (M := 28) j then 1 else 0

lemma fourBlockVec_ne_zero (j : Fin 7) : fourBlockVec j ≠ 0 := by
  intro h
  let i : Fin 28 := QuadTwoSided.blockIndex (M := 28) j 0
  have hi : i ∈ QuadTwoSided.blockCoords (M := 28) j :=
    mem_image.mpr ⟨0, mem_univ _, rfl⟩
  have hone : fourBlockVec j i = 1 := by simp [fourBlockVec, hi]
  have hzero : fourBlockVec j i = 0 := by rw [h]; rfl
  exact absurd (hone.symm.trans hzero) (by decide)

lemma fourBlockVec_bSupp (j : Fin 7) :
    bSupp (fourBlockVec j) = QuadTwoSided.blockCoords (M := 28) j := by
  ext i
  simp [bSupp, fourBlockVec]

lemma fourBlockVec_disjoint {j k : Fin 7} (hjk : j ≠ k) :
    Disjoint (bSupp (fourBlockVec j)) (bSupp (fourBlockVec k)) := by
  rw [fourBlockVec_bSupp, fourBlockVec_bSupp]
  exact QuadTwoSided.blockCoords_disjoint hjk

lemma quadSupport_eq_bSupp {M : ℕ} (x : Fin M → ZMod 2) :
    quadSupport x = bSupp x := by
  ext i
  simp [quadSupport, bSupp]

lemma bSupp_fourBlockSum (T : Finset (Fin 7)) :
    bSupp (blockSum fourBlockVec T) =
      QuadTwoSided.activeSupport (M := 28) T := by
  ext i
  constructor
  · intro hi
    have hne : blockSum fourBlockVec T i ≠ 0 := (mem_bSupp).mp hi
    rw [blockSum_apply] at hne
    obtain ⟨j, hjT, hj⟩ : ∃ j ∈ T, fourBlockVec j i ≠ 0 := by
      by_contra hnone
      apply hne
      refine sum_eq_zero ?_
      intro j hj
      by_contra hne'
      exact hnone ⟨j, hj, hne'⟩
    have : i ∈ QuadTwoSided.blockCoords (M := 28) j := by
      simpa [fourBlockVec] using hj
    exact mem_biUnion.mpr ⟨j, hjT, this⟩
  · intro hi
    obtain ⟨j, hjT, hij⟩ := mem_biUnion.mp hi
    have hdisj : ∀ a b, a ≠ b → Disjoint (bSupp (fourBlockVec a)) (bSupp (fourBlockVec b)) :=
      fun a b hab => fourBlockVec_disjoint hab
    have hbit : i ∈ bSupp (fourBlockVec j) := by
      rw [fourBlockVec_bSupp]; exact hij
    have : blockSum fourBlockVec T i = fourBlockVec j i :=
      blockSum_single fourBlockVec hdisj hjT hbit
    have hone : fourBlockVec j i = 1 := by simp [fourBlockVec, hij]
    rw [mem_bSupp, this, hone]
    decide

lemma e1e2e3_blockSum_zero (T : Finset (Fin 7)) :
    polyEval (e1e2e3 28) (blockSum fourBlockVec T) = 0 := by
  rw [polyEval, quadSupport_eq_bSupp, bSupp_fourBlockSum]
  exact e1e2e3_vanishes_on_fourBlocks T

/-- Every origin separator of `e₁ + e₂ + e₃` on `28` bits has degree at least `7`. -/
theorem e1e2e3_separator_degree_ge_seven {d : ℕ} (P : BoolPoly 28 d)
    (hsep : OriginSep P (e1e2e3 28)) : 7 ≤ d :=
  disjoint_zero_subcube_o_ge fourBlockVec fourBlockVec_ne_zero
    (fun _ _ hjk => fourBlockVec_disjoint hjk) (e1e2e3 28)
    e1e2e3_blockSum_zero P (f3Sep_of_originSep hsep)

theorem e1e2e3_originDegree_ge_seven :
    7 ≤ CoupledEquiv.originDegree (e1e2e3 28) := by
  obtain ⟨P, hP⟩ := CoupledEquiv.originDegree_spec (e1e2e3 28)
  exact e1e2e3_separator_degree_ge_seven P hP

theorem e1e2e3_originDegree_gt_six :
    6 < CoupledEquiv.originDegree (e1e2e3 28) :=
  Nat.lt_of_succ_le e1e2e3_originDegree_ge_seven

/-- Dual form of the same bound: a pointed `F₃` certificate through degree `6`. -/
theorem e1e2e3_certificate28 :
    ∃ μ, OriginSeparator.Certificate (e1e2e3 28) 6 μ :=
  (CoupledEquiv.lt_originDegree_iff_certificate (e1e2e3 28) 6).mp
    e1e2e3_originDegree_gt_six

end Mod6Statements
