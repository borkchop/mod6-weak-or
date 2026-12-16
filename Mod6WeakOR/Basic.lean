import Mathlib

open Finset

namespace Mod6Statements

/-- Multilinear polynomial of degree at most `d` over a finite point type `ι`,
given by coefficients on monomials (finsets of points) of size `1..d`.
Zero constant term is built in: the empty monomial has coefficient `0`. -/
structure Poly (R : Type) [Zero R] (ι : Type) [DecidableEq ι] (d : ℕ) where
  coeff : Finset ι → R
  coeff_eq_zero : ∀ s : Finset ι, s.card = 0 ∨ d < s.card → coeff s = 0

/-- Evaluation on the indicator of `V`: sum of coefficients of monomials
contained in `V`. -/
def eval {R : Type} [Zero R] [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    {d : ℕ} (p : Poly R ι d) (V : Finset ι) : R :=
  ∑ s ∈ V.powerset, p.coeff s

/-- Weak-OR pair with separate degrees: `q` over `ZMod 2` of degree `≤ a`,
`F` over `ZMod 3` of degree `≤ b`, no nonempty common zero. -/
def WeakORPair {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b) : Prop :=
  ∀ V : Finset ι, V.Nonempty → ¬ (eval q V = 0 ∧ eval F V = 0)

/-- `p` is invariant under every transposition of two points of `C`
(i.e. `C` is contained in a single swap class of `p`). -/
def SwapInvariant {R : Type} [Zero R] {ι : Type} [DecidableEq ι] {d : ℕ}
    (p : Poly R ι d) (C : Finset ι) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ s : Finset ι,
    p.coeff (s.image (Equiv.swap x y)) = p.coeff s

/-- A partition of the point set into swap classes. -/
def IsClassPartition {ι : Type} [Fintype ι] [DecidableEq ι]
    (classes : Finset (Finset ι)) : Prop :=
  (∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D) ∧
  classes.sup (fun C => C) = Finset.univ

/-- Smallest power of `p` strictly greater than `d` (for `d ≥ 1`;
for `d = 0` this is `p`). E.g. `nextPow 2 d` is the `P2` of the cube lemma
and `nextPow 3 d` is `P3`. -/
def nextPow (p d : ℕ) : ℕ := p ^ (Nat.log p d + 1)

/-- The class-size cap period: `L(a, b) = lcm (P2(a), P3(b))`.
For `a = b = d` this is the `L(d)` of the class-cap lemma. -/
def L (a b : ℕ) : ℕ := Nat.lcm (nextPow 2 a) (nextPow 3 b)

/-! ## Lucas's theorem in Mathlib (exact names, checked against
`Mathlib/Data/Nat/Choose/Lucas.lean`)

* `Choose.choose_modEq_choose_mod_mul_choose_div` :
  `choose n k ≡ choose (n % p) (k % p) * choose (n / p) (k / p) [ZMOD p]`
* `Choose.choose_modEq_choose_mod_mul_choose_div_nat` : the `[MOD p]` version.
* `Choose.lucas_theorem` : the full digit-product statement.
* `Choose.choose_pow_mul_pow_mul_modEq_choose_nat` :
  `choose (p ^ k * a) (p ^ k * b) ≡ choose a b [MOD p]`.

The two `example`s below pin the exact names and signatures. -/

example {n k p : ℕ} [Fact p.Prime] :
    Nat.choose n k ≡ Nat.choose (n % p) (k % p) * Nat.choose (n / p) (k / p)
      [MOD p] :=
  Choose.choose_modEq_choose_mod_mul_choose_div_nat

example {n k p : ℕ} [Fact p.Prime] :
    (Nat.choose n k : ℤ) ≡
      (Nat.choose (n % p) (k % p) : ℤ) * (Nat.choose (n / p) (k / p) : ℤ)
        [ZMOD (p : ℤ)] :=
  Choose.choose_modEq_choose_mod_mul_choose_div

end Mod6Statements
