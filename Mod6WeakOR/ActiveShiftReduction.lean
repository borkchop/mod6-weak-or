import Mod6WeakOR.DerivativeBlockLower
import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.PolarPlane
import Mod6WeakOR.FanoRank
import Mod6WeakOR.PinnedWitt

/-!
# Exact active-shift reduction

The product `P(x) P(x+a)` takes the same nonzero value at `0` and at `a`
whenever `P(a) ≠ 0`. Since the normalized derivative vanishes at `a`, that
degree-`2K` product is never an origin separator of the derivative. The
extra factor `1 - x_i` kills the value at `a` and produces a separator of
degree at most `2K + 1`. The reduction therefore applies only to shifts
with `q(a) = 1` and `P(a) ≠ 0`. Every nonzero support point of an origin
separator is such a shift, and the Reed–Muller bound supplies at least
`2^{N-K}` of them.

Polar rank of a cubic derivative is even, so rank at least five is rank
at least six. High rank does not force a large derivative origin degree;
that comparison is recorded computationally, not as a Lean theorem.
-/

open Finset

namespace Mod6Statements

def bpScale {N d : ℕ} (c : ZMod 3) (P : BoolPoly N d) : BoolPoly N d where
  coeff s := c * P.coeff s
  deg_le := fun s hs => by simp [P.deg_le s hs]

lemma bpEval_scale {N d : ℕ} (c : ZMod 3) (P : BoolPoly N d)
    (x : Fin N → ZMod 2) : bpEval (bpScale c P) x = c * bpEval P x := by
  simp [bpEval, bpScale, Finset.mul_sum]

lemma zmod3_mul_self_eq_one {c : ZMod 3} (h : c ≠ 0) : c * c = 1 := by
  revert c h
  decide

lemma originSep_of_f3Sep {N a K : ℕ} {P : BoolPoly N K}
    {q : Poly (ZMod 2) (Fin N) a} (h : F3Sep P q) :
    OriginSep (bpScale (bpEval P 0) P) q := by
  refine ⟨?_, ?_⟩
  · rw [bpEval_scale, zmod3_mul_self_eq_one h.1]
  · intro x hx hq
    have hq' : polyEval q x = 0 := by
      simpa [polyEval, bSupp_eq_quadSupport] using hq
    rw [bpEval_scale, h.2 x hx hq', mul_zero]

lemma originDegree_le_of_f3Sep {N a K : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (P : BoolPoly N K) (h : F3Sep P q) :
    CoupledEquiv.originDegree q ≤ K :=
  CoupledEquiv.originDegree_le_of_originSep q _ (originSep_of_f3Sep h)

/-- A nonzero value of an origin separator off the origin can occur only
where `q` itself is nonzero. -/
theorem originSep_support_positive {N a K : ℕ}
    {q : Poly (ZMod 2) (Fin N) a} {P : BoolPoly N K}
    (h : OriginSep P q) {x : Fin N → ZMod 2} (hx : x ≠ 0)
    (hP : bpEval P x ≠ 0) : eval q (bSupp x) = 1 := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  refine (h01 _).resolve_left ?_
  intro hq
  exact hP (h.2 x hx hq)

theorem originSep_polyEval_eq_one {N a K : ℕ}
    {q : Poly (ZMod 2) (Fin N) a} {P : BoolPoly N K}
    (h : OriginSep P q) {x : Fin N → ZMod 2} (hx : x ≠ 0)
    (hP : bpEval P x ≠ 0) : polyEval q x = 1 := by
  simpa [polyEval, bSupp_eq_quadSupport] using
    originSep_support_positive h hx hP

/-- The un-normalized product `P(x) P(x+a)` takes the value `P(a)` at both
`0` and `a`. -/
lemma twoK_product_eq_on_pair {N K : ℕ} (P : BoolPoly N K)
    (a x : Fin N → ZMod 2) (h0 : bpEval P 0 = 1)
    (hx : x = 0 ∨ x = a) :
    bpEval P x * bpEval P (x + a) = bpEval P a := by
  have hcancel : a + a = 0 := by
    funext i
    exact (by decide : ∀ u : ZMod 2, u + u = 0) (a i)
  rcases hx with rfl | rfl
  · simp [h0]
  · simp [hcancel, h0]

lemma derivPoly_self {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (a : Fin N → ZMod 2) : polyEval (derivPoly q a) a = 0 := by
  have hcancel : a + a = 0 := by
    funext i
    exact (by decide : ∀ u : ZMod 2, u + u = 0) (a i)
  rw [polyEval_derivPoly, hcancel, polyEval_zero]
  have h2 : polyEval q a + polyEval q a = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, this, zero_mul]
  rw [zero_add, h2]

/-- Degree `2K` is impossible for this product: it fails to vanish at the
nonzero derivative zero `a`. -/
theorem twoK_product_not_separator {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K)
    (hsep : OriginSep P q) {a : Fin N → ZMod 2} (ha : a ≠ 0)
    (hPa : bpEval P a ≠ 0) :
    ¬ F3Sep (bpMul P (bpTranslate P a)) (derivPoly q a) := by
  intro hG
  have hval : bpEval (bpMul P (bpTranslate P a)) a = bpEval P a := by
    rw [bpEval_mul, bpEval_translate]
    simpa using twoK_product_eq_on_pair P a a hsep.1 (Or.inr rfl)
  have hz : polyEval (derivPoly q a) a = 0 := derivPoly_self q a
  have : bpEval (bpMul P (bpTranslate P a)) a = 0 := hG.2 a ha hz
  exact hPa (hval.symm.trans this)

/-- Exact active-shift reduction. The hypothesis `P(a) ≠ 0` is essential:
without it the product vanishes at the origin. -/
theorem active_shift_reduction {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K)
    (hsep : OriginSep P q) {a : Fin N → ZMod 2} (ha : a ≠ 0)
    (hPa : bpEval P a ≠ 0) :
    ∃ G : BoolPoly N (2 * K + 1), F3Sep G (derivPoly q a) ∧
      polyEval q a = 1 := by
  have hqa : polyEval q a = 1 := originSep_polyEval_eq_one hsep ha hPa
  obtain ⟨i, hi⟩ := exists_one_coord ha
  refine ⟨shiftSeparator P a i, ?_, hqa⟩
  constructor
  · have hG := bpEval_shiftSeparator P a i 0
    simp only [zero_add] at hG
    have hfac : bpEval (bpOneSubVar i) 0 = 1 := by simp [bpEval_oneSubVar]
    rw [hG, hfac, mul_one, hsep.1, one_mul]
    exact hPa
  · intro x hx hQx
    rw [bpEval_shiftSeparator, bpEval_oneSubVar]
    have hpoly := polyEval_derivPoly q a x
    rw [hQx, hqa] at hpoly
    have hdiff : polyEval q (x + a) + polyEval q x = 1 := by
      have hcancel : ∀ b : ZMod 2, b + 1 = 0 → b = 1 := by decide
      exact hcancel _ hpoly.symm
    by_cases hxa : x = a
    · simp [hxa, hi]
    · have hxa0 : x + a ≠ 0 := by
        intro h
        apply hxa
        have hdouble : ∀ c : ZMod 2, c + c = 0 := by decide
        have hback : (x + a) + a = x := by
          funext j
          rw [add_assoc]
          simp [hdouble (a j)]
        rw [← hback, h, zero_add]
      have hsplit : polyEval q x = 0 ∨ polyEval q (x + a) = 0 := by
        have hbit : ∀ u v : ZMod 2, u + v = 1 → u = 0 ∨ v = 0 := by decide
        exact hbit _ _ (by rw [add_comm]; exact hdiff)
      have hf3 : F3Sep P q := f3Sep_of_originSep hsep
      rcases hsplit with hq0 | hqa0
      · have hP : bpEval P x = 0 := hf3.2 x hx hq0
        simp [hP]
      · have hP : bpEval P (x + a) = 0 := hf3.2 _ hxa0 hqa0
        simp [hP]

theorem active_shift_originDegree_le {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K)
    (hsep : OriginSep P q) {a : Fin N → ZMod 2} (ha : a ≠ 0)
    (hPa : bpEval P a ≠ 0) :
    CoupledEquiv.originDegree (derivPoly q a) ≤ 2 * K + 1 := by
  obtain ⟨G, hG, _⟩ := active_shift_reduction q P hsep ha hPa
  exact originDegree_le_of_f3Sep _ G hG

/-- If every separator of the derivative needs degree greater than
`2K + 1`, then every degree-`K` origin separator of `q` vanishes at `a`. -/
theorem hard_shift_forces_vanishing {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) {a : Fin N → ZMod 2}
    (ha : a ≠ 0)
    (hhard : ¬ ∃ G : BoolPoly N (2 * K + 1), F3Sep G (derivPoly q a))
    (P : BoolPoly N K) (hsep : OriginSep P q) :
    bpEval P a = 0 := by
  by_contra hPa
  obtain ⟨G, hG, _⟩ := active_shift_reduction q P hsep ha hPa
  exact hhard ⟨G, hG⟩

theorem hard_shift_originDegree {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) {a : Fin N → ZMod 2}
    (ha : a ≠ 0)
    (hdeg : 2 * K + 1 < CoupledEquiv.originDegree (derivPoly q a))
    (P : BoolPoly N K) (hsep : OriginSep P q) :
    bpEval P a = 0 := by
  refine hard_shift_forces_vanishing q ha ?_ P hsep
  rintro ⟨G, hG⟩
  exact (not_le_of_gt hdeg) (originDegree_le_of_f3Sep _ G hG)

/-- Reed–Muller support: a degree-`K` origin separator is nonzero on at
least `2^{N-K}` points, and every such nonzero point other than the origin
is a reducing shift. -/
theorem rm_reducing_shifts {N a K : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N K)
    (hsep : OriginSep P q) :
    2 ^ (N - K) ≤ (nzSet P).card ∧
      ∀ x ∈ nzSet P, x ≠ 0 → polyEval q x = 1 ∧ bpEval P x ≠ 0 := by
  refine ⟨bp_nonzero_card K N P ⟨0, by rw [hsep.1]; decide⟩, ?_⟩
  intro x hx hx0
  have hP : bpEval P x ≠ 0 := by
    simpa [nzSet, Finset.mem_filter] using hx
  exact ⟨originSep_polyEval_eq_one hsep hx0 hP, hP⟩

theorem polarRank_ge_five_iff_ge_six {N : ℕ} {q : Design.Point N → ZMod 2}
    (hq : DegLE 3 q) (a : Design.Point N) :
    5 ≤ Design.polarRank hq a ↔ 6 ≤ Design.polarRank hq a := by
  have he : Even (Design.polarRank hq a) := Design.deriv_polar_rank_even hq a
  constructor
  · intro h
    obtain ⟨k, hk⟩ := he
    omega
  · intro h
    omega

/-- For `N ≥ 26`, a cubic origin separator of degree less than `N/4`
forces a positive derivative of polar rank at least six. Rank at most
four is already excluded by `rank_four_origin`. -/
theorem cheap_separator_has_rank_six {N K : ℕ} (Q : Cubic N)
    (hN : 26 ≤ N) (hK : K < N / 4)
    (hsep : ∃ P : BoolPoly N K, OriginSep P Q) :
    ∃ a, polyEval Q a = 1 ∧
      6 ≤ Design.polarRank (degLE_polyEval Q) a := by
  by_contra hnone
  push Not at hnone
  have hr : ∀ a, polyEval Q a = 1 →
      Design.polarRank (degLE_polyEval Q) a ≤ 4 := by
    intro a ha
    have hlt : Design.polarRank (degLE_polyEval Q) a < 6 := hnone a ha
    have he : Even (Design.polarRank (degLE_polyEval Q) a) :=
      Design.deriv_polar_rank_even _ a
    obtain ⟨k, hk⟩ := he
    omega
  obtain ⟨P, hP⟩ := hsep
  have := Design.PolarPlane.rank_four_origin Q hN hr
  have hle : CoupledEquiv.originDegree Q ≤ K :=
    CoupledEquiv.originDegree_le_of_originSep Q P hP
  omega

end Mod6Statements
