import Mod6WeakOR.DerivativeBlockLower
import Mod6WeakOR.SliceCombination

open Finset

namespace Mod6Statements

/-!
# Coefficient correlation of shifted separators

The product separator `G_a(x) = P(x) P(x+a) (1 - x_i)` has degree at most
`2K+1`. An `F₃` combination

```
G_c(x) = ∑_a c_a G_a(x)
```

still has degree at most `2K+1`, and every term contains the factor `P(x)`.
Consequently any combination with nonzero origin value is again an origin
separator of `Z(q)`. The same combination separates a derivative only when
every participating shift has that derivative, or more generally only on
the common zero set of the participating derivatives.

If the combination happens to have vanishing coefficients above degree `D`,
the same evaluations are given by a polynomial of degree at most `D`.
Whether such a cancellation exists is an experimental question; the lemmas
below record the identities that do not depend on that search.
-/

def bpSmul {M d : ℕ} (c : ZMod 3) (P : BoolPoly M d) : BoolPoly M d where
  coeff s := c * P.coeff s
  deg_le := by
    intro s hs
    simp [P.deg_le s hs]

lemma bpEval_smul {M d : ℕ} (c : ZMod 3) (P : BoolPoly M d) (x : Fin M → ZMod 2) :
    bpEval (bpSmul c P) x = c * bpEval P x := by
  classical
  simp [bpEval, bpSmul, Finset.mul_sum]

/-- `F₃` combination of equally bounded polynomials. -/
noncomputable def bpComb {M d : ℕ} : List (ZMod 3 × BoolPoly M d) → BoolPoly M d
  | [] => bpZero
  | (c, P) :: rest => bpAdd (bpSmul c P) (bpComb rest)

lemma bpEval_comb {M d : ℕ} (terms : List (ZMod 3 × BoolPoly M d))
    (x : Fin M → ZMod 2) :
    bpEval (bpComb terms) x =
      (terms.map (fun t => t.1 * bpEval t.2 x)).sum := by
  induction terms with
  | nil => simp [bpComb, bpEval_zero_poly]
  | cons t rest ih =>
    cases t with
    | mk c P =>
      simp [bpComb, bpEval_add, bpEval_smul, ih]

/-- One summand of the coefficient-correlation combiner. -/
noncomputable def corrTerm {N K : ℕ} (P : BoolPoly N K)
    (a : Fin N → ZMod 2) (i : Fin N) (c : ZMod 3) :
    ZMod 3 × BoolPoly N (2 * K + 1) :=
  (c, shiftSeparator P a i)

noncomputable def corrComb {N K : ℕ} (P : BoolPoly N K)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3)) :
    BoolPoly N (2 * K + 1) :=
  bpComb (terms.map (fun t => corrTerm P t.1 t.2.1 t.2.2))

lemma bpEval_corrComb {N K : ℕ} (P : BoolPoly N K)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (x : Fin N → ZMod 2) :
    bpEval (corrComb P terms) x =
      (terms.map (fun t =>
        t.2.2 * (bpEval P x * bpEval P (x + t.1) * bpEval (bpOneSubVar t.2.1) x))).sum := by
  induction terms with
  | nil =>
    simp [corrComb, bpComb, bpEval_zero_poly]
  | cons t rest ih =>
    obtain ⟨a, i, c⟩ := t
    change
      bpEval (bpAdd (bpSmul c (shiftSeparator P a i)) (corrComb P rest)) x =
        c * (bpEval P x * bpEval P (x + a) * bpEval (bpOneSubVar i) x) +
          (rest.map (fun u =>
            u.2.2 * (bpEval P x * bpEval P (x + u.1) * bpEval (bpOneSubVar u.2.1) x))).sum
    rw [bpEval_add, bpEval_smul, bpEval_shiftSeparator, ih]

lemma bpEval_oneSubVar_zero {N : ℕ} (i : Fin N) :
    bpEval (bpOneSubVar i) 0 = 1 := by
  simp [bpEval_oneSubVar]

/-- At the origin the combiner is `P(0)` times the weighted sum of the
shift values `P(a)`, provided each chosen coordinate lies in the
corresponding shift. -/
lemma bpEval_corrComb_zero {N K : ℕ} (P : BoolPoly N K)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (hsupp : ∀ t ∈ terms, t.1 t.2.1 = 1) :
    bpEval (corrComb P terms) 0 =
      bpEval P 0 * (terms.map (fun t => t.2.2 * bpEval P t.1)).sum := by
  rw [bpEval_corrComb]
  have hzero : (0 : Fin N → ZMod 2) = 0 := rfl
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have ht : t.1 t.2.1 = 1 := hsupp t (by simp)
    have hrest : ∀ u ∈ rest, u.1 u.2.1 = 1 := fun u hu => hsupp u (by simp [hu])
    have hfac : bpEval (bpOneSubVar t.2.1) 0 = 1 := bpEval_oneSubVar_zero _
    have hP0 : (0 : Fin N → ZMod 2) + t.1 = t.1 := by simp
    simp only [List.map_cons, List.sum_cons, ih hrest, hfac, mul_one, hP0]
    ring

/-- The factor `P(x)` kills every term on the nonzero zeros of `q`. -/
lemma shiftSeparator_vanishes_on_q {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (P : BoolPoly N K) (hsep : F3Sep P q)
    (a : Fin N → ZMod 2) (i : Fin N) {x : Fin N → ZMod 2}
    (hx : x ≠ 0) (hq : polyEval q x = 0) :
    bpEval (shiftSeparator P a i) x = 0 := by
  rw [bpEval_shiftSeparator, hsep.2 x hx hq]
  simp

/-- Every coefficient combination of shift separators vanishes on
`Z(q) \ {0}`. -/
lemma corrComb_vanishes_on_q {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (P : BoolPoly N K) (hsep : F3Sep P q)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    {x : Fin N → ZMod 2} (hx : x ≠ 0) (hq : polyEval q x = 0) :
    bpEval (corrComb P terms) x = 0 := by
  rw [bpEval_corrComb]
  apply List.sum_eq_zero
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨t, _, rfl⟩ := hy
  have hP : bpEval P x = 0 := hsep.2 x hx hq
  simp [hP]

/-- A nonzero combination is an origin separator of `q`, with no
restriction on the shifts. The degree bound remains `2K+1`. -/
theorem corrComb_f3Sep_of_q {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (P : BoolPoly N K) (hsep : F3Sep P q)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (h0 : bpEval (corrComb P terms) 0 ≠ 0) :
    F3Sep (corrComb P terms) q :=
  ⟨h0, fun _x hx hq => corrComb_vanishes_on_q q P hsep terms hx hq⟩

/-- On a derivative zero, the usual shift separator vanishes, once the
shift is active and the frozen coordinate lies in the shift. -/
lemma shiftSeparator_vanishes_on_deriv {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K) (hsep : F3Sep P q)
    {a : Fin N → ZMod 2} {i : Fin N}
    (ha : polyEval q a = 1) (hi : a i = 1)
    {x : Fin N → ZMod 2} (hx : x ≠ 0)
    (hD : polyEval (derivPoly q a) x = 0) :
    bpEval (shiftSeparator P a i) x = 0 := by
  rw [bpEval_shiftSeparator, bpEval_oneSubVar]
  have hpoly := polyEval_derivPoly q a x
  rw [hD, ha] at hpoly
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
    rcases hsplit with hq0 | hqa0
    · have hP : bpEval P x = 0 := hsep.2 x hx hq0
      simp [hP]
    · have hP : bpEval P (x + a) = 0 := hsep.2 _ hxa0 hqa0
      simp [hP]

/-- Common-derivative class: if every shift realises the same derivative
`Q`, the combination vanishes on `Z(Q) \ {0}`. -/
lemma corrComb_vanishes_on_common_deriv {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K) (hsep : F3Sep P q)
    (Q : Poly (ZMod 2) (Fin N) d)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (hclass : ∀ t ∈ terms,
      polyEval q t.1 = 1 ∧ t.1 t.2.1 = 1 ∧
        ∀ y, polyEval (derivPoly q t.1) y = polyEval Q y)
    {x : Fin N → ZMod 2} (hx : x ≠ 0) (hQ : polyEval Q x = 0) :
    bpEval (corrComb P terms) x = 0 := by
  rw [bpEval_corrComb]
  apply List.sum_eq_zero
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hc := hclass t ht
  have hD : polyEval (derivPoly q t.1) x = 0 := by
    rw [hc.2.2 x, hQ]
  have hz := shiftSeparator_vanishes_on_deriv q P hsep hc.1 hc.2.1 hx hD
  rw [bpEval_shiftSeparator] at hz
  simp [hz]

/-- Common-derivative separator lemma. A nonzero combination whose shifts
all realise the same derivative is an origin separator of that derivative,
still of degree at most `2K+1`. -/
theorem corrComb_f3Sep_of_common_deriv {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K) (hsep : F3Sep P q)
    (Q : Poly (ZMod 2) (Fin N) d)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (hclass : ∀ t ∈ terms,
      polyEval q t.1 = 1 ∧ t.1 t.2.1 = 1 ∧
        ∀ y, polyEval (derivPoly q t.1) y = polyEval Q y)
    (h0 : bpEval (corrComb P terms) 0 ≠ 0) :
    F3Sep (corrComb P terms) Q :=
  ⟨h0, fun _x hx hQ => corrComb_vanishes_on_common_deriv q P hsep Q terms hclass hx hQ⟩

/-- Without a common derivative, the combination still vanishes on the
intersection of the participating derivative zero sets. -/
lemma corrComb_vanishes_on_deriv_inter {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K) (hsep : F3Sep P q)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (hshift : ∀ t ∈ terms, polyEval q t.1 = 1 ∧ t.1 t.2.1 = 1)
    {x : Fin N → ZMod 2} (hx : x ≠ 0)
    (hinter : ∀ t ∈ terms, polyEval (derivPoly q t.1) x = 0) :
    bpEval (corrComb P terms) x = 0 := by
  rw [bpEval_corrComb]
  apply List.sum_eq_zero
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hs := hshift t ht
  have hz := shiftSeparator_vanishes_on_deriv q P hsep hs.1 hs.2 hx (hinter t ht)
  rw [bpEval_shiftSeparator] at hz
  simp [hz]

/-- Degree-drop packaging: vanishing coefficients above `D` produce a
polynomial of degree at most `D` with the same evaluations. -/
def bpDropDeg {M d D : ℕ} (P : BoolPoly M d)
    (hz : ∀ s : Finset (Fin M), D < s.card → P.coeff s = 0) : BoolPoly M D where
  coeff := P.coeff
  deg_le := fun s hs => hz s hs

lemma bpEval_dropDeg {M d D : ℕ} (P : BoolPoly M d)
    (hz : ∀ s : Finset (Fin M), D < s.card → P.coeff s = 0)
    (x : Fin M → ZMod 2) :
    bpEval (bpDropDeg P hz) x = bpEval P x := rfl

/-- Cancellation lemma. If a common-derivative combination has no
coefficient above degree `D`, it yields a degree-`D` separator of that
derivative. -/
theorem corrComb_degree_drop_separator {N d K D : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K) (hsep : F3Sep P q)
    (Q : Poly (ZMod 2) (Fin N) d)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (hclass : ∀ t ∈ terms,
      polyEval q t.1 = 1 ∧ t.1 t.2.1 = 1 ∧
        ∀ y, polyEval (derivPoly q t.1) y = polyEval Q y)
    (h0 : bpEval (corrComb P terms) 0 ≠ 0)
    (hz : ∀ s : Finset (Fin N), D < s.card → (corrComb P terms).coeff s = 0) :
    F3Sep (bpDropDeg (corrComb P terms) hz) Q := by
  have hsepQ := corrComb_f3Sep_of_common_deriv q P hsep Q terms hclass h0
  refine ⟨?_, ?_⟩
  · simpa [bpEval_dropDeg] using hsepQ.1
  · intro x hx hQ
    simpa [bpEval_dropDeg] using hsepQ.2 x hx hQ

/-- The same cancellation, read as a separator of `q` rather than of a
derivative. The unrestricted combination vanishes on `Z(q)` for any
shifts, so a degree drop here improves a separator of `q` itself. -/
theorem corrComb_degree_drop_separator_q {N d K D : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (P : BoolPoly N K) (hsep : F3Sep P q)
    (terms : List ((Fin N → ZMod 2) × Fin N × ZMod 3))
    (h0 : bpEval (corrComb P terms) 0 ≠ 0)
    (hz : ∀ s : Finset (Fin N), D < s.card → (corrComb P terms).coeff s = 0) :
    F3Sep (bpDropDeg (corrComb P terms) hz) q := by
  have hsepQ := corrComb_f3Sep_of_q q P hsep terms h0
  refine ⟨?_, ?_⟩
  · simpa [bpEval_dropDeg] using hsepQ.1
  · intro x hx hq
    simpa [bpEval_dropDeg] using hsepQ.2 x hx hq

/-- Coordinate flip multiplies a top coefficient by `2 = -1` in `F₃`.
Translation therefore does not preserve top coefficients, and cancellation
of `∑ c_a P(x+a)` is a signed condition. -/
lemma bpFlip_coeff_of_mem {M d : ℕ} (P : BoolPoly M d) (i : Fin M)
    {s : Finset (Fin M)} (hi : i ∈ s) :
    (bpFlip P i).coeff s = 2 * P.coeff s := by
  simp [bpFlip, hi]

/-- Pointwise identity gate. If `P(0) = 1` and `P` vanishes on the nonzero
zeros of `q`, then
`((-1)^{q(x)} + 1) P(x) = -δ₀(x)` over `F₃`.
The left factor is `2` on `Z(q)` and `0` off `Z(q)`. This is an evaluation
identity: it does not produce a degree-`d` lift of `q` over `F₃`. -/
def f3ZeroLift (b : ZMod 2) : ZMod 3 := if b = 0 then 2 else 0

theorem separator_mod3_identity {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (P : BoolPoly N K)
    (h0 : bpEval P 0 = 1)
    (hvan : ∀ x, x ≠ 0 → polyEval q x = 0 → bpEval P x = 0) :
    ∀ x, f3ZeroLift (polyEval q x) * bpEval P x = if x = 0 then (2 : ZMod 3) else 0 := by
  intro x
  by_cases hx : x = 0
  · subst hx
    have hq0 : polyEval q 0 = 0 := polyEval_zero q
    simp [f3ZeroLift, hq0, h0]
  · by_cases hq : polyEval q x = 0
    · have hP : bpEval P x = 0 := hvan x hx hq
      simp [f3ZeroLift, hq, hP, hx]
    · have hq1 : polyEval q x = 1 :=
        ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) _).resolve_left hq
      simp [f3ZeroLift, hq1, hx]

end Mod6Statements
