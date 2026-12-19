# General `H₃` Coset-Collapse Obstruction

This note records the Lean 4 formalization of the general `H₃`
coset-collapse obstruction for group-invariant mod-6 weak-OR pairs, the
concrete kernel-checked applications, and the surrounding computational
verdicts.

All Lean statements live in `Mod6WeakOR/H3CosetCollapse.lean`, in the
namespace `Mod6Statements`. They build on the existing `Poly`, `eval`,
and `WeakORPair` definitions of `Mod6WeakOR/Basic.lean`. Every new
theorem is checked with `#print axioms` and uses only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`. There is no
`sorry` and no `native_decide`.

## Setting

Let `G` be a finite group acting on a finite type `ι`. A multilinear
polynomial `p` is `G`-invariant when
`p.coeff (g • S) = p.coeff S` for every group element and every
monomial. The monomial orbit of `S` is
`monomialOrbit S = {g • S | g ∈ G}`, and the orbit count is

```
c_O(V) = #{ S ∈ O | S ⊆ V }.
```

A weak-OR pair `(q, F)` consists of a `ZMod 2` polynomial `q` and a
`ZMod 3` polynomial `F`, both with zero constant term, such that no
nonempty indicator is a common zero.

## Lean theorems

### Orbit-divisibility vanishing

`orbit_divisibility_vanishing`: if `F` is `G`-invariant of degree `≤ d`
over `ZMod 3` and `3 ∣ c_O(V)` for every monomial orbit of size
`1 ≤ |S| ≤ d`, then `eval F V = 0`.

The proof expands a `G`-invariant evaluation as a linear combination of
orbit counts (`eval_eq_sum_orbitCount`) and kills each coefficient times
a multiple of `3`.

### Order-3 action mechanism

`order_three_orbitCount_modEq_fixed`: if `h³ = 1` and `h • V = V`, then
`h` partitions `{S ∈ O | S ⊆ V}` into orbits of size `1` or `3`. Hence

```
c_O(V) ≡ #{ S ∈ O | S ⊆ V ∧ h • S = S }  (mod 3).
```

Consequences formalized in the same file:

* `order_three_dvd_orbitCount_of_no_fixed`: if no monomial of `O`
  contained in `V` is `h`-fixed, then `3 ∣ c_O(V)`.
* `order_three_free_not_fixed_of_not_dvd_card` and
  `order_three_dvd_orbitCount_of_free_not_dvd_card`: a free order-3
  action cannot fix a set whose cardinality is not divisible by `3`, so
  those orbit counts vanish automatically.
* `order_three_fixed_triples_eq_free_orbits` and
  `order_three_fixed_triples_card`: if `V` is a union of `3k` free
  `h`-orbits of size `3`, the `h`-fixed 3-element monomials contained
  in `V` are exactly those orbits and number `3k ≡ 0 (mod 3)`.
* `order_three_dvd_degree_three_orbitCount`: under the same free-union
  hypothesis, if every such fixed triple lies in a degree-3 orbit `O`,
  then `3 ∣ c_O(V)`.

### Forced `q`-equation

`forced_q_equation`: for a `G`-invariant degree-`≤ d` weak-OR pair
`(q, F)`, every nonempty `V` with `3 ∣ c_O(V)` for every orbit of size
`1..d` forces `eval q V = 1` in `ZMod 2`.

### Certificate inconsistency

`h3_certificate_inconsistency`: let `V₁, …, V_m` be nonempty sets each
satisfying the orbit-divisibility hypothesis. If an odd subfamily `I`
has `∑_{i ∈ I} c_O(V_i)` even for every monomial orbit of size `1..d`,
then no `G`-invariant degree-`≤ d` weak-OR pair exists.

The forced equations give `∑_{i ∈ I} q(1_{V_i}) = |I| = 1` in `ZMod 2`,
while the even orbit-count sums make the same total `0`.

`h3_no_certificate_of_pair` is the contrapositive: existence of a
`G`-invariant pair precludes every such odd XOR-to-zero certificate.

### Symmetric BBR non-exclusion

The pair `(e₁, e₁)` on five points is a symmetric weak-OR pair of
degree `≤ 2`:

* `bbr5_weakORPair`
* `bbr5q_groupInvariant`, `bbr5F_groupInvariant` for the `S₅`-action
* `bbr5_forced_equations_consistent`
* `bbr5_h3_nonexclusion`

The last theorem is the contrapositive of
`h3_certificate_inconsistency`: because a symmetric pair exists, no odd
XOR-to-zero `H₃` certificate exists, and the forced equations are
consistent. The obstruction therefore does not falsely exclude
symmetric BBR pairs.

### Concrete `C₃` application

`c3_fin6_degree_one_unsat`: there is no `C₃`-invariant degree-`≤ 1`
weak-OR pair on six points. The group `Cyc3` acts by cycling
`{0,1,2}` and `{3,4,5}`. The three sets `{0,1,2}`, `{3,4,5}`, and the
full set each have every degree-1 orbit count divisible by `3`, and
the three forced equations XOR to `0 = 1`. The finite checks
`c3_orbit_divisibility` and `c3_xor_certificate` are kernel `decide`
proofs.

## Computational `H₃` applications

The following finite-group searches instantiate the same forced-equation
and XOR-certificate pattern. They are computational verdicts, not Lean
kernel theorems.

* **`AGL(1, 37)`, degree 4, `N = 37`.** There are `K = 64` monomial
  orbits. On all `1,365` unions of `3k` cosets of
  `H₃ = {1, 10, 26} ≤ F₃₇×`, every orbit count is divisible by `3`.
  The forced `F₂` system has rank `56/64` and collapses the `2⁶⁴`
  invariant `q`-space to exactly `256` admissible `q`. Parallel
  WalkSAT found `0/256` solutions.
* **`PGL(2, 53)`.** A 19-equation `H₃` certificate is UNSAT.
* **`PSL(2, 53)`.** A 41-equation `H₃` certificate is UNSAT.
* **`AGL(3, 3) wr C₂` and `AGL(1, 27) wr C₂`.** Each has a 3-equation
  `H₃` UNSAT certificate, matching the shape of the Lean `C₃`
  six-point example.

Symmetric BBR survives for the complementary reason: on the five-point
pair above, the forced equations are realized by an actual invariant
weak-OR pair, so the certificate theorem's hypotheses cannot be met.

## Fixed-defect `d = 4`, `N = 37` verdicts

These are the non-invariant fixed-defect searches that avoid subgroup
mod-3 collapse.

* `r = 9`: **VERIFIED UNSAT** by Kissat in 34.19s, with drat-trim in
  39.86s.
* `r = 10`: **CHECKED UNSAT** across 16/16 cubes, dual-solver
  Kissat+CaDiCaL on cube `c15`, and 8/16 cubes drat-trim verified.
* `r = 12`: **UNKNOWN** at the 20-minute cap.

## Axiom check

`Mod6WeakOR/Axioms.lean` prints the axioms of every new main theorem.
Each print is exactly `[propext, Classical.choice, Quot.sound]`.
