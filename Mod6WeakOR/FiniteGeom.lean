import Mod6WeakOR.CubicExtremals
import Mod6WeakOR.CubicShift
import Mod6WeakOR.KernelAcid
import Mod6WeakOR.CubicDesign

open Finset

namespace Mod6Statements

/-! ## Finite-geometry / quadratic obstructions and a quadratic capture

A weak-OR pair whose binary component has degree at most `2` produces the
ternary separator `1 - F²` of degree at most `2d`. The quadratic origin
bound then forces `N ≤ 6d + 2`. In particular no quadratic, bent,
Maiorana–McFarland, or trace-form binary component can realise the record
targets `d = 3, N ≥ 28`, `d = 4, N ≥ 37`, or `d = 7, N ≥ 78`.

The same separator argument, without a quadratic hypothesis, gives
`N ≤ 2^{r+1} d + r` whenever `deg q ≤ r`. A family with both degrees
`o(√N)` therefore needs the binary degree to tend to infinity.

The complete quadratic `e₂` on ten variables, paired with an explicit
non-symmetric ternary quadratic, is a weak-OR pair. That matches the
standing degree-2 record `N = 10` and satisfies `N > d²`.
-/

/-- Raise a polynomial degree bound without changing coefficients. -/
def raisePoly {R : Type} [Zero R] {ι : Type} [DecidableEq ι] {a b : ℕ}
    (h : a ≤ b) (p : Poly R ι a) : Poly R ι b where
  coeff := p.coeff
  coeff_eq_zero := by
    intro s hs
    apply p.coeff_eq_zero
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (lt_of_le_of_lt h hs)

lemma eval_raisePoly {R : Type} [Zero R] [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    {a b : ℕ} (h : a ≤ b) (p : Poly R ι a) (V : Finset ι) :
    eval (raisePoly h p) V = eval p V :=
  rfl

lemma weakORPair_raise_left {ι : Type} [DecidableEq ι] {a b d : ℕ} (h : a ≤ b)
    {q : Poly (ZMod 2) ι a} {F : Poly (ZMod 3) ι d}
    (hp : WeakORPair q F) : WeakORPair (raisePoly h q) F := by
  intro V hV hboth
  apply hp V hV
  simpa [eval_raisePoly] using hboth

/-- **Quadratic binary component.** If `deg q ≤ 2` and `deg F ≤ d`, then
`N ≤ 6d + 2`. -/
theorem quadratic_weakOR_card_le_six {N a d : ℕ} (ha : a ≤ 2)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) : N ≤ 6 * d + 2 := by
  let q2 := raisePoly ha q
  have hp2 : WeakORPair q2 F := weakORPair_raise_left ha hpair
  have hsep := originSep_of_weakOR q2 F hp2
  have hle := originLE_of_originSep q2 (separatorOf F) hsep
  have hdiv : N / 3 ≤ 2 * d := Embedding.quadratic_origin q2 hle
  have hN := fraction_ground_le (t := 3) (by omega) hdiv
  have hrew : 3 * (2 * d) + (3 - 1) = 6 * d + 2 := by ring
  rwa [hrew] at hN

/-- Quadratic binary components cannot reach the degree-3 target `N ≥ 28`. -/
theorem quadratic_no_d3_n28 {N a : ℕ} (ha : a ≤ 2) (hN : 28 ≤ N)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) 3)
    (hpair : WeakORPair q F) : False := by
  have := quadratic_weakOR_card_le_six ha q F hpair
  omega

/-- Quadratic binary components cannot reach the degree-4 target `N ≥ 37`. -/
theorem quadratic_no_d4_n37 {N a : ℕ} (ha : a ≤ 2) (hN : 37 ≤ N)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) 4)
    (hpair : WeakORPair q F) : False := by
  have := quadratic_weakOR_card_le_six ha q F hpair
  omega

/-- Quadratic binary components cannot reach the degree-7 target `N ≥ 78`. -/
theorem quadratic_no_d7_n78 {N a : ℕ} (ha : a ≤ 2) (hN : 78 ≤ N)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) 7)
    (hpair : WeakORPair q F) : False := by
  have := quadratic_weakOR_card_le_six ha q F hpair
  omega

/-- For `d ≥ 7`, a quadratic binary component cannot satisfy `N > d²`. -/
theorem quadratic_not_superdquadratic {N a d : ℕ} (ha : a ≤ 2) (hd : 7 ≤ d)
    (hN : d * d < N)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) : False := by
  have hle := quadratic_weakOR_card_le_six ha q F hpair
  have hmul : 7 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hlin : 6 * d + 2 < 7 * d := by omega
  omega

/-- Fixed binary degree forces linear ternary degree:
`deg q ≤ r` and `deg F ≤ d` imply `N ≤ 2^{r+1} d + r`. -/
theorem fixed_binary_degree_linear {N r d : ℕ}
    (q : Poly (ZMod 2) (Fin N) r) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) : N ≤ 2 ^ (r + 1) * d + r :=
  Design.weakOR_bound hpair

/-! ## Complete quadratic capture on ten variables -/

def finMask10 (s : Finset (Fin 10)) : ℕ :=
  s.sum fun i => 2 ^ i.val

def completeQCoeff (s : Finset (Fin 10)) : ZMod 2 :=
  if s.card = 2 then 1 else 0

def completeQ : Poly (ZMod 2) (Fin 10) 2 where
  coeff := completeQCoeff
  coeff_eq_zero := by
    intro s hs
    rcases hs with hs | hs
    · have : s.card ≠ 2 := by omega
      simp [completeQCoeff, this]
    · have : s.card ≠ 2 := by omega
      simp [completeQCoeff, this]

def completeFMaskCoeff (m : ℕ) : ZMod 3 :=
  match m with
  | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 1
  | 8 => 2 | 9 => 1 | 10 => 1 | 12 => 1
  | 16 => 2 | 17 => 1 | 18 => 1 | 20 => 1 | 24 => 1
  | 32 => 2 | 33 => 1 | 34 => 1 | 36 => 1 | 40 => 1 | 48 => 1
  | 64 => 2 | 65 => 1 | 66 => 1 | 68 => 1 | 72 => 1 | 80 => 1 | 96 => 1
  | 128 => 1 | 129 => 2 | 130 => 2 | 132 => 2 | 136 => 2 | 144 => 2
  | 160 => 2 | 192 => 2
  | 256 => 2 | 384 => 1
  | 512 => 2 | 513 => 1 | 514 => 1 | 516 => 1 | 520 => 1 | 528 => 1
  | 544 => 1 | 576 => 1 | 640 => 2
  | _ => 0

def completeFCoeff (s : Finset (Fin 10)) : ZMod 3 :=
  completeFMaskCoeff (finMask10 s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma completeFMaskCoeff_eq_zero_of_card {s : Finset (Fin 10)}
    (hs : s.card = 0 ∨ 2 < s.card) : completeFMaskCoeff (finMask10 s) = 0 := by
  revert hs
  revert s
  decide

def completeF : Poly (ZMod 3) (Fin 10) 2 where
  coeff := completeFCoeff
  coeff_eq_zero := by
    intro s hs
    exact completeFMaskCoeff_eq_zero_of_card hs

def completeBad (V : Finset (Fin 10)) : Bool :=
  V.Nonempty && decide (eval completeQ V = 0) && decide (eval completeF V = 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma complete_no_bad : (univ.filter fun V : Finset (Fin 10) => completeBad V) = ∅ := by
  decide

theorem complete_weakORPair : WeakORPair completeQ completeF := by
  intro V hV hboth
  have hmem : V ∈ univ.filter fun W : Finset (Fin 10) => completeBad W := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp [completeBad, hV, hboth.1, hboth.2]
  simp [complete_no_bad] at hmem

theorem complete_card_gt_sq : 2 * 2 < 10 := by decide

/-- The complete quadratic pair is a degree-2 weak-OR pair on ten variables
with `N > d²`. -/
theorem complete_quadratic_capture :
    WeakORPair completeQ completeF ∧ 2 * 2 < 10 :=
  ⟨complete_weakORPair, complete_card_gt_sq⟩

end Mod6Statements
