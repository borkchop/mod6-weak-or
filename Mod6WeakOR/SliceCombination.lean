import Mod6WeakOR.FlatHitting

open Finset

namespace Mod6Statements

/-! ## Combinations of translates

`bp_eval_product_list` builds a polynomial of degree `l.length * d` whose
value is `∏_v P(x+v)`. Two facts stop a uniform improvement of that degree.

* The product can collapse. On two bits, `P = 1 + x₀` translated by `e₁`
  multiplies to the constant `1`, degree `0 < 2`.
* The product can be exactly as large as the bound. On four bits the
  degree-`1` polynomial below, translated over a `2`-flat, has multilinear
  degree `4`. No degree-`≤ 3` polynomial agrees with that function, so the
  factor `l.length` in `bp_eval_product_list` is sharp already at length `4`.

The symmetric combination `∑_v P(x+v)²` does stay within degree `2d` for a
list of any length. It does not certify that every translate is nonzero:
`P = 1 + 2x₀` on one bit has `P(0)² + P(1)² = 1` while `P(1) = 0`. A
slice-rank or Croot–Lev–Pach decomposition that only produces a low-degree
symmetric combination of the translates therefore does not replace the
product in `exists_coset`.
-/

/-- Möbius inversion of a function on the subset lattice, with an explicit
fuel bound so the recursion reduces in the kernel. `fuel` must exceed `s.card`. -/
def mobiusFuel {α : Type*} [DecidableEq α] : ℕ → (Finset α → ZMod 3) → Finset α → ZMod 3
  | 0, _, _ => 0
  | n + 1, f, s => f s - ∑ t ∈ s.powerset.erase s, mobiusFuel n f t

lemma mobiusFuel_congr {α : Type*} [DecidableEq α] {f g : Finset α → ZMod 3}
    (h : ∀ s, f s = g s) : ∀ n s, mobiusFuel n f s = mobiusFuel n g s := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro s
    simp only [mobiusFuel, h]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    exact ih t

lemma coeff_eq_mobiusFuel {M d : ℕ} (P : BoolPoly M d) (s : Finset (Fin M))
    {n : ℕ} (hn : s.card < n) :
    P.coeff s = mobiusFuel n (fun t => bpEval P (indicator t)) s := by
  classical
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [mobiusFuel, coeff_eq_eval_sub]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hlt : t.card < s.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht), Finset.ne_of_mem_erase ht⟩)
    exact ih t (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn))

/-! ### Collapse -/

def collapseP : BoolPoly 2 1 where
  coeff s := if s = ∅ ∨ s = {0} then 1 else 0
  deg_le := by
    intro s hs
    have hcard : s.card ≤ 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ s
    have htwo : s.card = 2 := by omega
    have hU : s = univ :=
      Finset.eq_univ_of_card s (by simpa [Fintype.card_fin] using htwo)
    have hne1 : (univ : Finset (Fin 2)) ≠ ∅ := by simp
    have hne2 : (univ : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
    simp [hU, hne1, hne2]

def collapseShift : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0

theorem translate_product_can_collapse :
    collapseShift ≠ 0 ∧
      ∀ x : Fin 2 → ZMod 2,
        bpEval collapseP x * bpEval collapseP (x + collapseShift) = 1 := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 1
    simp [collapseShift] at this
  · intro x
    revert x
    decide

/-! ### The length factor is attained -/

def sharpCoeff (s : Finset (Fin 4)) : ZMod 3 :=
  (if s = ∅ then 1 else 0) +
    ∑ i : Fin 4, if s = {i} then (if i = 0 ∨ i = 2 then 2 else 1) else 0

def sharpP : BoolPoly 4 1 where
  coeff := sharpCoeff
  deg_le := by
    intro s hs
    have hempty : s ≠ ∅ := by
      intro h
      simp [h] at hs
    have hsing : ∀ i : Fin 4, s ≠ {i} := by
      intro i hi
      have : s.card = 1 := by simp [hi]
      omega
    have hconst : (if s = ∅ then (1 : ZMod 3) else 0) = 0 := by simp [hempty]
    have hsum : ∑ i : Fin 4,
        (if s = {i} then (if i = 0 ∨ i = 2 then (2 : ZMod 3) else 1) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right (hsing i)]
    simp [sharpCoeff, hconst, hsum]

def sharpA : Fin 4 → ZMod 2 := fun i => if i = 0 ∨ i = 3 then 1 else 0

def sharpB : Fin 4 → ZMod 2 := fun i => if i = 1 ∨ i = 2 then 1 else 0

/-- `P(x) P(x+a) P(x+b) P(x+a+b)` for the witness polynomial. -/
def sharpProd (x : Fin 4 → ZMod 2) : ZMod 3 :=
  bpEval sharpP x * bpEval sharpP (x + sharpA) * bpEval sharpP (x + sharpB) *
    bpEval sharpP (x + sharpA + sharpB)

theorem sharpProd_top_coeff :
    mobiusFuel 5 (fun t => sharpProd (indicator t)) (univ : Finset (Fin 4)) = 1 := by
  decide

theorem sharp_shifts_span_a_flat :
    sharpA ≠ 0 ∧ sharpB ≠ 0 ∧ sharpA ≠ sharpB ∧ sharpA + sharpB ≠ 0 := by
  decide

theorem flat_product_degree_bound_sharp :
    ∀ R : BoolPoly 4 3, ¬ ∀ x, bpEval R x = sharpProd x := by
  intro R hR
  have hzero : R.coeff univ = 0 := R.deg_le _ (by simp [Fintype.card_fin])
  have hmob := coeff_eq_mobiusFuel R (univ : Finset (Fin 4)) (n := 5)
    (by simp [Fintype.card_fin])
  have hfun : ∀ t, bpEval R (indicator t) = sharpProd (indicator t) :=
    fun t => hR (indicator t)
  have hcong := mobiusFuel_congr hfun 5 (univ : Finset (Fin 4))
  have htop := sharpProd_top_coeff
  have : (1 : ZMod 3) = 0 := by
    rw [← htop, ← hcong, ← hmob, hzero]
  exact absurd this (by decide)

/-! ### Sums of squares stay degree `2d` and do not certify -/

def bpZero {M d : ℕ} : BoolPoly M d where
  coeff _ := 0
  deg_le := fun _ _ => rfl

def bpAdd {M d : ℕ} (P Q : BoolPoly M d) : BoolPoly M d where
  coeff s := P.coeff s + Q.coeff s
  deg_le := fun s hs => by simp [P.deg_le s hs, Q.deg_le s hs]

lemma bpEval_zero_poly {M d : ℕ} (x : Fin M → ZMod 2) : bpEval (bpZero (M := M) (d := d)) x = 0 := by
  simp [bpEval, bpZero]

lemma bpEval_add {M d : ℕ} (P Q : BoolPoly M d) (x : Fin M → ZMod 2) :
    bpEval (bpAdd P Q) x = bpEval P x + bpEval Q x := by
  classical
  simp [bpEval, bpAdd, Finset.sum_add_distrib]

def bpSq {M d : ℕ} (P : BoolPoly M d) : BoolPoly M (d + d) := bpMul P P

lemma bpEval_sq {M d : ℕ} (P : BoolPoly M d) (x : Fin M → ZMod 2) :
    bpEval (bpSq P) x = bpEval P x * bpEval P x :=
  bpEval_mul P P x

noncomputable def translatedSquares {M d : ℕ} (P : BoolPoly M d) :
    List (Fin M → ZMod 2) → BoolPoly M (d + d)
  | [] => bpZero
  | a :: as => bpAdd (bpTranslate (bpSq P) a) (translatedSquares P as)

lemma bpEval_translatedSquares {M d : ℕ} (P : BoolPoly M d)
    (l : List (Fin M → ZMod 2)) (x : Fin M → ZMod 2) :
    bpEval (translatedSquares P l) x =
      (l.map (fun a => bpEval P (x + a) * bpEval P (x + a))).sum := by
  induction l with
  | nil => simp [translatedSquares, bpEval_zero_poly]
  | cons a as ih =>
    simp [translatedSquares, bpEval_add, bpEval_translate, bpEval_sq, ih]

def missP : BoolPoly 1 1 where
  coeff s := if s = ∅ then 1 else 2
  deg_le := by
    intro s hs
    have : s.card ≤ 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ s
    omega

theorem square_sum_misses_a_zero :
    ∃ a : Fin 1 → ZMod 2,
      bpEval missP a = 0 ∧
        bpEval missP 0 * bpEval missP 0 + bpEval missP a * bpEval missP a ≠ 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · decide
  · decide

end Mod6Statements
