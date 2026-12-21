# Wave 25D: circuit, Huang, decision-tree, and NOF reductions

Target: the mod-6 weak degree of `OR_N`. A polynomial `P` over `Z/6`,
normalized by `P(0) = 0`, weakly represents `OR_N` when `P(x) ≠ 0` for every
nonzero Boolean `x`. Tardos–Barrington give degree `Ω(log N)`. The arguments
below were checked on explicit pairs through `N = 24`. None of them proves a
universal bound stronger than that logarithmic bound.

Replay:

```
g++ -O3 -std=c++17 experiments/wave25d/spectral_circuit.cpp -o /tmp/spectral_circuit
/tmp/spectral_circuit
python3 experiments/wave25d/verify.py
```

The Python checker rebuilds every pair from its definition. It prints
`VERIFIED` only after the full-cube weak-OR test, and `TAMPER_REJECTED` only
after each altered table is rejected.

## Verified lemmas

### 1. Depth-2 circuit form

If `P` over `Z/6` has multilinear degree `d`, `P(0) = 0`, and `P(x) ≠ 0` for
`x ≠ 0`, then `OR_N` is computed by a depth-2 circuit: the bottom gates are
ANDs of fan-in at most `d`, and the top gate outputs `1` exactly when a
weighted sum of those ANDs is nonzero modulo `6`. The number of AND gates is
at most `∑_{j=1}^d binom(N, j)`.

This is the circuit reading already recorded by Tardos and Barrington. If
`d = O(log N)`, the size is quasipolynomial. The scan records the resulting
size ceilings at `N = 8, 16, 24`.

### 2. Disjointness lift

Set `R(x, y) = P(x_1 y_1, …, x_N y_N)`. Then `R(x, y) = 0` if and only if
`DISJ_N(x, y) = 1`. Each monomial of degree `j` in `P` becomes a monomial of
degree `2j` in the `2N` variables, so `deg R ≤ 2d`.

The checker confirms the zero test on every pair of inputs in the low
`min(N, 8)` coordinates of each witness.

### 3. Intersection-matrix rank

Let `M^{(2)}_{x,y} = q(x ∧ y)` over `F_2` and `M^{(3)}_{x,y} = F(x ∧ y)` over
`F_3`, where `(q, F)` is the CRT pair of `P`. Then

```
rank_{F_2} M^{(2)} ≤ ∑_{j=0}^{deg q} binom(N, j),
rank_{F_3} M^{(3)} ≤ ∑_{j=0}^{deg F} binom(N, j).
```

The weight-1 columns with `q(e_i) ≠ 0` are the corresponding coordinate
functions, hence independent over `F_2`, and likewise over `F_3`. The scan
checks both sides for every witness with `N ≤ 10`.

The integer lift of `P` with values in `{0, …, 5}` is a different matrix. Its
rank over `Q` is not bounded by the `Z/6` monomial count, because the
integer-valued function can have real degree larger than the `Z/6` degree.

### 4. Rank sandwich does not beat `Ω(log N)`

The lower bound coming from weight-1 columns is at most `N`. The upper bound
is at most `∑_{j≤d} binom(N, j)`. The inequality `N ≤ ∑_{j≤d} binom(N, j)`
holds for every `d ≥ 1`. On the degree-2 matching pair at `N = 10`, the
`F_2` rank is `15`, while `2^{N/2} = 32`. A universal rank lower bound of
`2^{N/2}` is therefore false, and the rank sandwich cannot force
`d = ω(log N)`.

### 5. Number-on-forehead protocol

If `deg P ≤ d`, then in the `(d+1)`-party number-on-forehead model every
monomial of `P` misses at least one player. That player can evaluate the
monomial, and the players can add the partial sums with `(d+1)⌈log_2 6⌉`
bits. The checker confirms the ownership premise for every witness of
arity at most `16`.

`OR_N` already has a one-bit number-on-forehead protocol for every number of
parties at least `2`: any player who sees a `1` announces it. Grolmusz's
communication lower bound therefore applies to the generalized inner product
and does not apply to `OR`. The same obstruction is stated in the
Tardos–Barrington paper.

### 6. Huang conjugation barrier

Let `A` be Huang's signed adjacency matrix of the `N`-cube, so `A^2 = N I`.
The scan checks this identity on every basis vector for `N ≤ 10`, and the
independent checker repeats it for `N ≤ 6`.

For an arbitrary Boolean function `q`, let `D` be the diagonal matrix
`D_{xx} = (-1)^{q(x)}`. The conjugate `H = D A D` still satisfies `H^2 = N I`,
and every edge entry remains `±1`. Huang's principal-submatrix argument uses
only those two facts, so it returns the same induced-degree conclusion for
`H` as for `A`. The `F_2` values of a weak-OR pair therefore do not change
the spectral bound. The checker confirms `(D A D)^2 = N I` on the degree-2
two-block pair at `N = 10`.

### 7. Huang on the zero set and on level sets

Huang's hypothesis is `|H| > 2^{N-1}`. For the Barrington–Beigel–Rudich
divisibility pairs used here, `Z(q)` is the set of weights divisible by a
power of `2`. Flipping one bit changes the weight by `1`, so `Z(q)` is an
independent set, its Huang spectral radius is `0`, and for every `N ≤ 16`
one has `|Z(q)| ≤ 2^{N-1}`. The hypothesis fails on `Z(q)`.

The zero level set of a normalized weak representation is the singleton
`{0}`. The largest level set of the `N = 24` divisibility pair has size
`11138764 > 2^{23}`, so Huang does apply to that level set: some point has
induced degree at least `√24`. The scan measures induced degree `24` there.
The same conclusion is available for the accepting set of `OR` itself, whose
induced degree at a weight-1 point is `N-1`, with no reference to a
polynomial. A level-set application of Huang therefore does not constrain
the weak degree.

### 8. Query and sensitivity barrier

Every decision tree for `OR_N` has depth `N`. The sensitivity and the block
sensitivity of `OR_N` are both `N`. Huang's theorem gives only
`s(OR_N) ≥ √N`, which is already weaker than the true sensitivity. These
quantities belong to `OR_N` itself and do not depend on the degree of a
weak representation.

### 9. Finite witnesses refute several superlogarithmic formulae

The following pairs are weak-OR pairs:

| pair | `N` | degree |
| --- | ---: | ---: |
| linear sum | 5 | 1 |
| matching, five pairs | 10 | 2 |
| two blocks of five | 10 | 2 |
| divisibility construction | 24 | 8 |

Consequently none of `d ≥ ⌈√N⌉`, `d ≥ ⌈log_2 N⌉`, `d ≥ ⌈N/4⌉`, or
`d ≥ ⌈√N⌉` deduced from Huang sensitivity holds for every `N`. The
asymptotic Tardos–Barrington bound is untouched: its explicit ceiling
`4 d 2^d` is `32` at degree `2` and `8192` at degree `8`, and every listed
pair lies below the corresponding ceiling.

## Circuit consequences for the named targets

Assume `OR_N` has mod-6 weak degree `O(log N)`.

* `OR_N` and `DISJ_N` already lie in `AC^0`. A quasipolynomial depth-2
  `MOD_6` circuit for `OR` does not move either function into a class with a
  known lower bound.
* Inner product lies in `ACC^0[2]`. The disjointness lift produces a weak
  representation of `DISJ`, or of its negation, of degree `O(log N)`. No
  known 2-party lower bound forbids that degree.
* Whether `MOD_5` or `MAJ_N` lies in `ACC^0[6]` is open. The low-degree
  hypothesis yields a quasipolynomial simulation of AND and OR by `MOD_6`
  circuits, which is the known collapse of `qCC^0` into `qACC^0`. That
  collapse is not a contradiction with any currently proved lower bound for
  `MOD_5`, `MAJ`, `IP`, or `DISJ`.

Williams' algorithmic method, Viola's correlation bounds, and the
Green–Tao / Chattopadhyay–Hansen–Koucký estimates constrain classes that
already contain `OR`, or else constrain functions whose membership in
`ACC^0` is open. The reductions above do not produce a function in the
second group from a degree-`O(log N)` weak representation of `OR`.

## What the scan does not show

The scan does not prove `d = ω(log N)`, and it does not improve the
Tardos–Barrington exponent. The divisibility pairs are upper-bound
constructions: degree `8` on `24` bits is an upper bound on the weak degree,
not a lower bound. A candidate inequality is retained only when no verified
pair exceeds it, and retention on this list is not a proof.
