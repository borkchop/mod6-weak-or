import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.QLinear

/-!
# Joint `(q, b)` degree versus the origin-separator relaxation

A weak-OR partner `F` of degree `b` produces the square-form separator
`1 - F²` of degree at most `2b`. The converse does not need squaring:
an origin separator `P` of degree `K` produces the partner `1 - P` of
degree `K`. Consequently the least partner degree is at most the origin
degree, and the origin degree is at most twice the least partner degree.

The nonlinear conditions `b(0) = 0` and `b(x) ≠ 0` on `Z(q) \ {0}` therefore
cannot force the partner degree above the unrestricted separator degree.
A `{0,1}`-valued separator is a stricter requirement than an arbitrary
separator, and the square `1 - F²` is always `{0,1}`-valued.
-/

open Finset

namespace Mod6Statements
namespace JointSquare

/-- Least degree of a ternary weak-OR partner of `q`. The partner
`1 - originIndicator` shows that the set of degrees is nonempty. -/
noncomputable def partnerDegree {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) : ℕ :=
  sInf {b : ℕ | ∃ F : Poly (ZMod 3) (Fin M) b, WeakORPair q F}

lemma partner_set_nonempty {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    ({b : ℕ | ∃ F : Poly (ZMod 3) (Fin M) b, WeakORPair q F}).Nonempty := by
  refine ⟨M, CoupledEquiv.partnerOf (CoupledEquiv.originIndicator M), ?_⟩
  exact (CoupledEquiv.origin_sep_to_weakOR q (CoupledEquiv.originIndicator M)
    (CoupledEquiv.originIndicator_originSep q)).1

theorem partnerDegree_spec {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    ∃ F : Poly (ZMod 3) (Fin M) (partnerDegree q), WeakORPair q F := by
  simpa [partnerDegree] using Nat.sInf_mem (partner_set_nonempty q)

theorem partnerDegree_le_of_pair {M a b : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (F : Poly (ZMod 3) (Fin M) b) (hpair : WeakORPair q F) :
    partnerDegree q ≤ b :=
  Nat.sInf_le ⟨F, hpair⟩

/-- Every origin separator of degree `K` yields a partner of degree `K`. -/
theorem partnerDegree_le_originDegree {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    partnerDegree q ≤ CoupledEquiv.originDegree q := by
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec q
  exact partnerDegree_le_of_pair q (CoupledEquiv.partnerOf P)
    (CoupledEquiv.origin_sep_to_weakOR q P hsep).1

/-- Squaring a minimum-degree partner bounds the origin degree by twice that degree. -/
theorem originDegree_le_two_mul_partnerDegree {M a : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) :
    CoupledEquiv.originDegree q ≤ 2 * partnerDegree q := by
  obtain ⟨F, hpair⟩ := partnerDegree_spec q
  exact CoupledEquiv.originDegree_le_two_mul q F hpair

/-- The partner degree and the origin degree differ by at most the squaring factor. -/
theorem partner_origin_sandwich {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    partnerDegree q ≤ CoupledEquiv.originDegree q ∧
      CoupledEquiv.originDegree q ≤ 2 * partnerDegree q :=
  ⟨partnerDegree_le_originDegree q, originDegree_le_two_mul_partnerDegree q⟩

/-- The nonlinear partner condition cannot sit strictly above the separator degree. -/
theorem not_originDegree_lt_partnerDegree {M a : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) :
    ¬ CoupledEquiv.originDegree q < partnerDegree q :=
  not_lt_of_ge (partnerDegree_le_originDegree q)

/-- `P` separates the origin on `Z(q)` and takes only the values `0` and `1`. -/
def Sep01 {M a d : ℕ} (P : BoolPoly M d) (q : Poly (ZMod 2) (Fin M) a) : Prop :=
  OriginSep P q ∧ ∀ x, bpEval P x = 0 ∨ bpEval P x = 1

lemma sep01_originSep {M a d : ℕ} {P : BoolPoly M d} {q : Poly (ZMod 2) (Fin M) a}
    (h : Sep01 P q) : OriginSep P q :=
  h.1

/-- A `{0,1}`-separator is an ordinary separator, so its degree is at least the origin degree. -/
theorem originDegree_le_of_sep01 {M a d : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (P : BoolPoly M d) (h : Sep01 P q) :
    CoupledEquiv.originDegree q ≤ d :=
  CoupledEquiv.originDegree_le_of_originSep q P h.1

lemma zmod3_sq_eq_zero_or_one (x : ZMod 3) : x ^ 2 = 0 ∨ x ^ 2 = 1 := by
  have h : ∀ y : ZMod 3, y ^ 2 = 0 ∨ y ^ 2 = 1 := by decide
  exact h x

lemma one_sub_sq_eq_zero_or_one (x : ZMod 3) :
    (1 - x ^ 2 = 0) ∨ (1 - x ^ 2 = 1) := by
  rcases zmod3_sq_eq_zero_or_one x with h | h <;> simp [h]

/-- The square-form separator of a partner takes only the values `0` and `1`. -/
theorem separatorOf_sep01 {M a b : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (F : Poly (ZMod 3) (Fin M) b) (hpair : WeakORPair q F) :
    Sep01 (separatorOf F) q := by
  refine ⟨originSep_of_weakOR q F hpair, ?_⟩
  intro x
  have heval : bpEval (separatorOf F) x = 1 - (eval F (bSupp x)) ^ 2 := by
    simpa [bpEval, separatorOf] using sum_oneSubSqCoeff F (bSupp x)
  rw [heval]
  exact one_sub_sq_eq_zero_or_one _

/-- A minimum partner produces a `{0,1}`-separator of degree at most twice the partner degree. -/
theorem exists_sep01_of_partnerDegree {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    ∃ P : BoolPoly M (2 * partnerDegree q), Sep01 P q := by
  obtain ⟨F, hpair⟩ := partnerDegree_spec q
  exact ⟨separatorOf F, separatorOf_sep01 q F hpair⟩

end JointSquare
end Mod6Statements
