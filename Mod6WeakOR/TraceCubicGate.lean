import Mod6WeakOR.VanishingEnlargement
import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.E123N28
import Mod6WeakOR.KernelAcid

/-!
# Trace cubics and the unrestricted hard-shift threshold

`Tr(x^3)` is quadratic over `F₂`, while `Tr(x^7)` is cubic. The concrete
eight-bit cubic `Tr(x^7)` contains a disjoint zero cube of dimension `4`,
so every `F₃` origin separator has degree at least `4`.

Origin degree never exceeds the arity. Consequently, if `2K+2 > N`, no
derivative can meet the hard-shift threshold of `VanishingEnlargement`.
-/

open Finset

set_option maxRecDepth 100000

namespace Mod6Statements

/-- The origin indicator has degree at most the arity, so the origin
degree of every binary polynomial is at most `N`. -/
theorem originDegree_le_arity {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a) :
    CoupledEquiv.originDegree q ≤ N :=
  CoupledEquiv.originDegree_le_of_originSep q (CoupledEquiv.originIndicator N)
    (CoupledEquiv.originIndicator_originSep q)

/-- Raise the degree bound of a Boolean polynomial. -/
def bpRaise {M d e : ℕ} (h : d ≤ e) (P : BoolPoly M d) : BoolPoly M e where
  coeff := P.coeff
  deg_le := fun s hs => P.deg_le s (lt_of_le_of_lt h hs)

lemma bpEval_raise {M d e : ℕ} (h : d ≤ e) (P : BoolPoly M d)
    (x : Fin M → ZMod 2) : bpEval (bpRaise h P) x = bpEval P x :=
  rfl

lemma f3Sep_raise {N a d e : ℕ} (h : d ≤ e) (P : BoolPoly N d)
    (q : Poly (ZMod 2) (Fin N) a) (hs : F3Sep P q) :
    F3Sep (bpRaise h P) q := by
  refine ⟨?_, ?_⟩
  · simpa [bpEval_raise] using hs.1
  · intro x hx hq
    simpa [bpEval_raise] using hs.2 x hx hq

/-- If the hard-shift threshold already exceeds the arity, the derivative
admits a separator of degree `2K+1`. -/
theorem derivative_separator_of_threshold_gt {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (a : Fin N → ZMod 2)
    (hN : N ≤ 2 * K + 1) :
    ∃ G : BoolPoly N (2 * K + 1), F3Sep G (derivPoly q a) := by
  obtain ⟨P, hP⟩ := CoupledEquiv.originDegree_spec (derivPoly q a)
  have hdeg : CoupledEquiv.originDegree (derivPoly q a) ≤ 2 * K + 1 :=
    le_trans (originDegree_le_arity (derivPoly q a)) hN
  refine ⟨bpRaise hdeg P, ?_⟩
  exact f3Sep_raise hdeg P (derivPoly q a) (f3Sep_of_originSep hP)

/-- The hard-shift hypothesis of `hard_shift_vanishes` is impossible once
`2K+2 > N`. -/
theorem not_hard_shift_of_arity_lt {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (a : Fin N → ZMod 2)
    (hN : N < 2 * K + 2) :
    ¬ ∀ G : BoolPoly N (2 * K + 1), ¬ F3Sep G (derivPoly q a) := by
  intro hhard
  obtain ⟨G, hG⟩ := derivative_separator_of_threshold_gt q a (Nat.le_of_lt_succ hN)
  exact hhard G hG

/-! ## Concrete eight-bit traces -/

/-- Support of a bit mask inside `Fin 8`. -/
def maskFinset8 (m : ℕ) : Finset (Fin 8) :=
  univ.filter fun i => m.testBit i.val

lemma maskFinset8_card_le (m : ℕ) : (maskFinset8 m).card ≤ 8 :=
  card_le_univ _

/-- Algebraic normal form of `Tr(x^7)` on `F_{2^8}`, polynomial basis for
`x^8+x^4+x^3+x+1`. Every listed mask has weight at most `3`. -/
def tr7Masks : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 20, 21, 24, 25, 28, 32, 34, 36, 37,
    38, 40, 41, 49, 50, 64, 65, 69, 70, 72, 73, 74, 82, 96, 97, 104, 128,
    130, 132, 136, 144, 145, 146, 148, 161, 162, 164, 168, 193, 196, 200, 208]

/-- Algebraic normal form of the quadratic control `Tr(x^3)` on the same
field. Every listed mask has weight at most `2`. -/
def tr3Masks : List ℕ :=
  [6, 8, 12, 18, 20, 32, 36, 40, 48, 64, 72, 80, 128, 132, 160]

def maskOfFinset8 (s : Finset (Fin 8)) : ℕ :=
  ∑ i ∈ s, 2 ^ i.val

def trace7m8 : Poly (ZMod 2) (Fin 8) 3 where
  coeff s := if maskOfFinset8 s ∈ tr7Masks then 1 else 0
  coeff_eq_zero := by
    decide

def trace3m8 : Poly (ZMod 2) (Fin 8) 2 where
  coeff s := if maskOfFinset8 s ∈ tr3Masks then 1 else 0
  coeff_eq_zero := by
    decide

/-- The listed cubic mask `7 = {0,1,2}` occurs, so the eight-bit
`Tr(x^7)` model has a degree-3 term. -/
theorem trace7m8_cubic_term : trace7m8.coeff (maskFinset8 7) = 1 := by
  decide

/-- The quadratic control has no cubic term. -/
theorem trace3m8_no_cubic (s : Finset (Fin 8)) (hs : 2 < s.card) :
    trace3m8.coeff s = 0 :=
  trace3m8.coeff_eq_zero s (Or.inr hs)

/-- Indicator vector of a bit mask. -/
def maskVec8 (m : ℕ) : Fin 8 → ZMod 2 :=
  fun i => if m.testBit i.val then 1 else 0

/-- Four pairwise disjoint zeros of the eight-bit cubic `Tr(x^7)`. -/
def trace7Cube : Fin 4 → Fin 8 → ZMod 2
  | 0 => maskVec8 1
  | 1 => maskVec8 12
  | 2 => maskVec8 18
  | 3 => maskVec8 224

lemma trace7Cube_ne_zero (i : Fin 4) : trace7Cube i ≠ 0 := by
  fin_cases i <;> decide

lemma trace7Cube_disjoint {i k : Fin 4} (hik : i ≠ k) :
    Disjoint (bSupp (trace7Cube i)) (bSupp (trace7Cube k)) := by
  fin_cases i <;> fin_cases k <;> first | exact (hik rfl).elim | decide

lemma trace7Cube_zero (T : Finset (Fin 4)) :
    polyEval trace7m8 (blockSum trace7Cube T) = 0 := by
  revert T
  decide

/-- Every origin separator of the eight-bit cubic `Tr(x^7)` has degree
at least `4`. -/
theorem trace7m8_separator_degree_ge_four {d : ℕ} (P : BoolPoly 8 d)
    (hsep : OriginSep P trace7m8) : 4 ≤ d :=
  disjoint_zero_subcube_o_ge trace7Cube trace7Cube_ne_zero
    (fun _ _ hik => trace7Cube_disjoint hik) trace7m8
    trace7Cube_zero P (f3Sep_of_originSep hsep)

theorem trace7m8_originDegree_ge_four :
    4 ≤ CoupledEquiv.originDegree trace7m8 := by
  obtain ⟨P, hP⟩ := CoupledEquiv.originDegree_spec trace7m8
  exact trace7m8_separator_degree_ge_four P hP

theorem trace7m8_originDegree_gt_three :
    3 < CoupledEquiv.originDegree trace7m8 :=
  Nat.lt_of_succ_le trace7m8_originDegree_ge_four

/-- Dual form: a pointed `F₃` certificate through degree `3`. -/
theorem trace7m8_certificate :
    ∃ μ, OriginSeparator.Certificate trace7m8 3 μ :=
  (CoupledEquiv.lt_originDegree_iff_certificate trace7m8 3).mp
    trace7m8_originDegree_gt_three

/-- The eight-bit quadratic control `Tr(x^3)` inherits the quadratic
origin bound `⌊8/3⌋ = 2`. -/
theorem trace3m8_origin_ge_two {k : ℕ}
    (ho : Embedding.OriginLE (Embedding.zeros trace3m8) k) : 8 / 3 ≤ k :=
  Embedding.quadratic_origin trace3m8 ho

end Mod6Statements
