# Wave 32C: non-abelian group rings and AG-curve codes

Target: an explicit mod-6 weak-OR pair past the standing ceilings
`N = 27, 36, 53, 66, 77`, or a family with `d = o(√N)`, or a `Z/6Z`
matching-vector family with asymptotic constant `c > 1/2`.

No target witness was captured. Lean was not added.

A weak-OR pair is a binary polynomial `q` and a ternary polynomial `F`,
both of degree at most `d` and both zero at the origin, with no nonzero
Boolean input on which both vanish.

## Verdict

| attack | result |
|---|---|
| Hermitian unital `2-(28,4,1)`, fully invariant `d = 3` | exhaustive UNSAT, 7775 pairs, 24030 subset orbits |
| Hermitian point stabilizer, `d = 3`, `N = 28` | 6000 samples, no hit |
| `S_3 ≀ S_4` on 24 regular points, `d = 3`, `N = 28` | 8000 samples, no hit |
| dihedral order 12, two regular copies, `d = 3`, `N = 28` | 8000 samples, no hit |
| `SL_2(F_3)` and `A_4 × Z_2` regular actions, `d = 3`, `N = 28` | 8000 samples each, no hit |
| `GL_2(F_2)` | isomorphic to `S_3`, covered by the wreath sample |
| Hermitian / Suzuki / norm-trace evaluation pullbacks | measured degrees above the target degree, except low-degree coordinate sums whose zero sets are linear and already obstructed by the counting engine |
| `d = 4` block-symmetric pair on `N = 37 = 36+1` | exhaustive UNSAT on that restricted family |
| `d = 4`, `N = 37` sparse sample | 200 samples, no low-weight survivor; unrestricted search `UNKNOWN` |
| `d = 5,6,7` at `N = 54,67,78` | `UNKNOWN` |
| non-abelian `Z/6Z` matching vectors, `m ≤ 12` | sizes at most 21, far below the standing finite records; no `c > 1/2` family |

The sample rows are not UNSAT certificates. They only record that the
listed random invariant or sparse pairs failed.

## Hermitian unital

The Fermat model `x^4 + y^4 + z^4 = 0` in `PG(2,9)` has 28 points.
Every pair of points lies in a unique block of size 4, and there are 63
blocks. The unitary matrices over `F_9`, together with the Frobenius
twist, induce 12096 permutations of the 28 points.

Degree-`≤ 3` monomials fall into 5 orbits: one orbit of 28 singletons,
one orbit of 378 pairs, and three triple orbits of sizes 252, 1008 and
2016. The 252-orbit is the set of triples contained in a block. An
invariant pair is therefore one of `2^5 · 3^5 − 1 = 7775` nonzero
coefficient assignments.

The same group has 24030 orbits on the Boolean cube. Evaluating an
invariant pair on one representative of each orbit is an exact
certificate. Every nonzero invariant pair has a common zero on that
list. The independent checker rebuilds the unital, the group, the
monomial orbits and the 24030 representatives, and repeats the census.

The affine Hermitian curve `y^3 + y = x^4` over `F_9` has 27 points.
The Boolean predicate that the sum of the selected `x`-coordinates has
trace zero has algebraic normal degree 17, so it is not a degree-3
polynomial. The same degree obstruction appears for the isotropic-sum
predicate on the 28 unital points.

## Other curves

| curve | field | affine points |
|---|---|---:|
| Hermitian `y^2 + y = x^3` | `F_4` | 8 |
| Hermitian `y^3 + y = x^4` | `F_9` | 27 |
| Hermitian `y^4 + y = x^5` | `F_16` | 64 |
| Suzuki | `F_8` | 64 |
| norm-trace `x^7 = Tr(y)` | `F_8` | 32 |

A coordinate-sum predicate on an `F_2`-linear field model can have low
degree, but its zero set is a linear subspace. For `d = 3` and `N = 28`,
or `d = 4` and `N = 37`, a codimension-`≤ 4` zero subspace is larger than
`∑_{j ≤ 2d} binom(N,j)`, so the counting engine already excludes a
ternary partner of degree `d`.

The full cube on `N = 37` was not scanned. That row stays `UNKNOWN`.

## Matching vectors

A family of size `M` in dimension `m` is a list of pairs `(u_i, v_i)` in
`(Z/6Z)^m` with diagonal inner product `0` and off-diagonal inner product
nonzero, modulo 6.

`S_3` left-translate encodings, `S_3` trace encodings, and `SL_2(F_3)`
matrix encodings produced valid families of size at most 21. Those sizes
do not improve the finite records already stored in this repository, and
a finite table cannot move the asymptotic constant past `c = 1/2`.

## Replay

```bash
g++ -O3 -std=c++17 -o /tmp/wave32c_verify experiments/wave32c/verify.cpp
/tmp/wave32c_verify
```

The checker prints `VERIFIED`, `TAMPER_REJECTED`, and
`TARGET_WITNESS none`. It rebuilds every algebraic object from the field
equations. It does not read the search logs.

Search logs, if regenerated, each finish inside the three-minute cap:

```bash
g++ -O3 -std=c++17 -o /tmp/wave32c_search experiments/wave32c/search.cpp
/tmp/wave32c_search experiments/wave32c
g++ -O3 -std=c++17 -o /tmp/wave32c_groups experiments/wave32c/groups_search.cpp
/tmp/wave32c_groups experiments/wave32c
g++ -O3 -std=c++17 -o /tmp/wave32c_curves experiments/wave32c/curves_search.cpp
/tmp/wave32c_curves experiments/wave32c
g++ -O3 -std=c++17 -o /tmp/wave32c_mv experiments/wave32c/mv_search.cpp
/tmp/wave32c_mv experiments/wave32c
g++ -O3 -std=c++17 -o /tmp/wave32c_followup experiments/wave32c/followup.cpp
/tmp/wave32c_followup experiments/wave32c
```
