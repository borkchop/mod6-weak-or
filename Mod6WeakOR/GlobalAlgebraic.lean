import Mod6WeakOR.OriginSeparator
import Mod6WeakOR.EvenCubeSharp

/-!
# Global algebraic obstructions for mod-6 weak-OR

These lemmas bypass recursive block restriction. They record the
global facts used by the Wave 24C census:

* a weak-OR pair remains a common-zero condition after substituting
  coordinatewise AND, so the disjointness pattern is exactly the common
  zero pattern of the two AND-composed polynomials;
* an origin separator cannot stay nonzero on a linear flat whose
  dimension exceeds the binary degree;
* a coordinate subcube through the origin inside the zero set forces
  the separator degree to be at least the dimension of that subcube.

None of these statements improves the Tardos–Barrington scale
`d = Ω(log N)`. The nonzero-flat obstruction is the global core of
`weakOR_ground_le`, whose cost remains `2^{deg q}`.
-/

open Finset

namespace Mod6Statements
namespace GlobalAlgebraic

/-- Coordinatewise AND of two Boolean subsets. -/
def andSupport {ι : Type} [DecidableEq ι] (A B : Finset ι) : Finset ι :=
  A ∩ B

lemma andSupport_eq_empty_iff {ι : Type} [DecidableEq ι] (A B : Finset ι) :
    andSupport A B = ∅ ↔ Disjoint A B := by
  simp [andSupport, Finset.disjoint_iff_inter_eq_empty]

/-- AND-composition of a weak-OR pair: the two polynomials vanish
simultaneously on `x ∧ y` if and only if the supports are disjoint. -/
theorem weakOR_and_common_zero {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (hpair : WeakORPair q F) (A B : Finset ι) :
    (eval q (andSupport A B) = 0 ∧ eval F (andSupport A B) = 0) ↔
      Disjoint A B := by
  constructor
  · intro h
    by_contra hdisj
    have hne : (andSupport A B).Nonempty := by
      rw [Finset.ne_empty_iff_nonempty.symm]
      intro hempty
      exact hdisj ((andSupport_eq_empty_iff A B).mp hempty)
    exact hpair (andSupport A B) hne h
  · intro hdisj
    have hempty : andSupport A B = ∅ := (andSupport_eq_empty_iff A B).mpr hdisj
    constructor
    · simp [eval, hempty, q.coeff_eq_zero ∅ (Or.inl rfl)]
    · simp [eval, hempty, F.coeff_eq_zero ∅ (Or.inl rfl)]

/-- An origin separator cannot be nonzero at every point of a linear
flat of dimension strictly larger than the binary degree. This is the
global replacement for a recursive block restriction: the contradiction
uses only the vanishing of a low-degree binary sum on a large flat. -/
theorem originSep_forbids_nonzero_flat {M a d k : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (P : BoolPoly M d)
    (hsep : OriginSep P q) (ha : a < k)
    (φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2))
    (hinj : Function.Injective φ)
    (hnz : ∀ ε, bpEval P (φ ε) ≠ 0) : False := by
  obtain ⟨ε, hε, hq⟩ := exists_flat_zero q ha φ
  have hx : φ ε ≠ 0 := by
    intro h0
    exact hε (hinj (by simp [h0]))
  have hP0 : bpEval P (φ ε) = 0 := hsep.2 (φ ε) hx hq
  exact hnz ε hP0

/-- If a weak-OR pair exists, the associated separator `1 - F²` cannot
stay nonzero on a flat of dimension `deg q + 1`. -/
theorem weakOR_forbids_nonzero_flat {M a b k : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair q F) (ha : a < k)
    (φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2))
    (hinj : Function.Injective φ)
    (hnz : ∀ ε, bpEval (separatorOf F) (φ ε) ≠ 0) : False :=
  originSep_forbids_nonzero_flat q (separatorOf F)
    (originSep_of_weakOR q F hpair) ha φ hinj hnz

/-- Every singleton coordinate is covered by the pair: if `q` vanishes
on `{i}`, then `F` cannot vanish there. -/
theorem weakOR_covers_singletons {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (hpair : WeakORPair q F) (i : ι) :
    eval q {i} ≠ 0 ∨ eval F {i} ≠ 0 := by
  have hne : ({i} : Finset ι).Nonempty := Finset.singleton_nonempty i
  have h := hpair {i} hne
  exact not_and_or.mp h

/-- A coordinate subcube through the origin inside `Z(q)` forces every
origin separator to have degree at least the dimension of the subcube. -/
theorem originSep_degree_ge_coord_subcube {M a d : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (P : BoolPoly M d)
    (hsep : OriginSep P q) (T : Finset (Fin M))
    (hT : ∀ V : Finset (Fin M), V ⊆ T → eval q V = 0) :
    T.card ≤ d := by
  refine coordinateSubcube_degree_ge T d P.coeff P.deg_le ?_
  intro V hV
  have heval : bpEval P (indicator V) = ∑ s ∈ V.powerset, P.coeff s :=
    bpEval_indicator P V
  by_cases hV0 : V = ∅
  · subst hV0
    have h0 : bpEval P 0 = 1 := hsep.1
    have hind : indicator (∅ : Finset (Fin M)) = 0 := by
      funext i
      simp [indicator]
    rw [← heval, hind, h0]
    simp
  · have hq : eval q (bSupp (indicator V)) = 0 := by
      rw [bSupp_indicator]
      exact hT V hV
    have hx : indicator V ≠ 0 := by
      intro h0
      apply hV0
      have := congrArg bSupp h0
      simpa [bSupp_indicator, bSupp_zero] using this
    have hP0 : bpEval P (indicator V) = 0 := hsep.2 (indicator V) hx hq
    rw [← heval, hP0]
    simp [hV0]

end GlobalAlgebraic
end Mod6Statements
