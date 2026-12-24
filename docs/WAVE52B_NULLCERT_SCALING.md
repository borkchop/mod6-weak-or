# Wave 52B: scaling the F₃ null-certificate method

**Question.** Can the F₃ null-certificate dual of the ternary origin degree prove
`N ≤ O(α^d)` with `α < 2`, or `d = ω(log N)`, for mod-6 weak-OR?

**Verdict.** No. The method is exactly the dual of the origin-degree separator
problem. Its universal analytic form is the design induction, which loses a
factor 2 at each drop of binary degree and therefore has base 2. Explicit
families already force the dual threshold to sit at or above the known
exponential constructions. High rank does not repair this: at `N = 11`,
`s = 2`, every tested high-rank quadratic admits a certificate, and the
obstruction appears only once the binary degree grows.

No Lean formalization is included. The results below are either short
linear-algebra arguments, exhaustive finite checks, or cited theorems already
in the repository.

## 1. Setting and the exact criterion

A `(d, s)` pair on `N` variables is a binary polynomial `h` of degree at most
`d` with `h(0) = 0`, and a ternary polynomial `F` of degree at most `s` with
`F(0) = 0`, such that no nonzero `x ∈ {0,1}^N` has `F(x) = 0` and `h(x) = 0`.
`M(d, s)` is the largest such `N`.

Write `Z(h) = {x : h(x) = 0}` and let `o₃(Z)` be the least degree of a
ternary multilinear polynomial equal to `1` at the origin and `0` on
`Z \ {0}`. If a degree-`s` partner `F` exists, then `1 - F²` is such a
separator of degree at most `2s`, so `o₃(Z(h)) ≤ 2s`.

**Criterion.** `Z` admits an F₃-valued `μ`, supported on `Z`, with `μ(0) ≠ 0`
and

```
Σ_{x ∈ Z} μ(x) x^T  ≡  0  (mod 3)    for every monomial |T| ≤ k,
```

if and only if `o₃(Z) > k`. The origin evaluation row then lies in the
F₃-span of the evaluation rows of `Z \ {0}` on monomials of degree `≤ k`.

This is the dual already recorded in `GluedOrigin.md` and
`CoupledEquiv.lt_originDegree_iff_certificate`. The checker in
`experiments/wave52b_nullcert/nullcert.c` decides the span condition by exact
bit-sliced elimination over `F₃`. `verify_nullcert.py` repeats the decision
with a separate row reduction.

The criterion is a relaxation of weak-OR. It asks whether any degree-`2s`
separator exists, not whether that separator is a square `1 - F²`. Wave 48
already records a cell where `o₃ ≤ 4` while no quadratic partner exists.
A missing certificate refutes every partner. An existing separator does not
produce a partner.

## 2. Codimension-k zero subspaces

If `V ⊆ Z(h)`, every separator of `Z(h)` restricts to a separator of `V`, so
`o₃(Z(h)) ≥ o₃(V)`. A certificate through degree `2s` is therefore forced as
soon as `o₃(V) > 2s`.

### Coordinate subspaces

If `V` is a coordinate subspace of codimension `k`, the origin indicator on
`V` has ternary degree `N - k`, because multilinear representation on the
Boolean cube is unique. Thus `o₃(V) = N - k`. The dual method refutes such
an `h` once `N - k > 2s`, i.e. for `N > 2s + k`.

### General codimension 2

Coordinate changes in `GL(N, F₂)` do not preserve ternary degree, so a
general codimension-2 subspace can have much smaller origin degree.

**Construction.** Fix one coordinate to `0` and impose even parity on the
remaining `N - 1` bits. The resulting codimension-2 subspace is an even cube
of dimension `N - 1`, whose origin degree is `⌊(N - 1)/2⌋`. This was checked
for `6 ≤ N ≤ 11`.

**Exhaustive lower bound.** Every codimension-2 linear subspace was scanned
for `N ≤ 11`. In every case a certificate through degree `⌊(N - 1)/2⌋ - 1`
exists, so `o₃ ≥ ⌊(N - 1)/2⌋`. The same scan for codimension 1 recovers the
even-cube minimum `⌊N/2⌋`, and for codimension 3 the minimum is at least
`⌊(N - 2)/2⌋` through `N = 9`.

| `N` | codim-2 subspaces | certified through `⌊(N-1)/2⌋ - 1` | failures |
|---:|---:|---:|---:|
| 8 | 10,795 | yes | 0 |
| 9 | 43,435 | yes | 0 |
| 10 | 174,251 | yes | 0 |
| 11 | 698,027 | yes | 0 |

So, in this range, the worst codimension-2 zero subspace has
`o₃ = ⌊(N - 1)/2⌋`.

**Dual block-collapsing threshold.** A certificate through degree `2s` is
forced for every such subspace once `⌊(N - 1)/2⌋ > 2s`. The last `N` at
which the extremal subspace can still have `o₃ ≤ 2s` is

```
N ≤ 4s + 2.
```

This is tight for the dual test: at `N = 4s + 2` the extremal subspace has
`o₃ = 2s`, so no degree-`2s` certificate exists. The values `s = 1 → N = 6`
and `s = 2 → N = 10` match that equality. At `N = 11`, `s = 2`, the same
subspace has `o₃ = 5 > 4`, and the exhaustive scan found no smaller
codimension-2 origin degree.

The formula `⌊(N - k + 1)/2⌋` does **not** extend to every codimension. The
even-weight subcode of the `[7,4]` Hamming code is a codimension-4 subspace
of `F₂^7` with origin degree `1`, while `⌊(7 - 4 + 1)/2⌋ = 2`. For growing
codimension the worst subspace is a low origin-degree linear code, and the
collapsing hypothesis becomes weak.

The matching lower bound `o₃(V) ≥ ⌊(N - 1)/2⌋` for every codimension-2
subspace is verified for `N ≤ 11`. It is not claimed here as a theorem for
all `N`.

## 3. What forces a certificate, and what blocks one

A certificate exists precisely when the degree-`k` evaluation map on `Z`
misses the origin indicator. Several standard quantities constrain that map,
and none of them removes the base-2 loss.

* **Size.** If `|Z|` is larger than the number of monomials of degree `≤ k`
  and the evaluation rows have full rank, the origin row is automatically in
  the span. A random set of density `1/2` is in this regime for `k = o(N)`.
  Zero sets of low-degree binary polynomials are not random: their evaluation
  rank can stay far below the ambient dimension.
* **Subspace containment.** A large zero subspace forces a large origin
  degree only when that subspace itself has large origin degree. Section 2
  shows that the worst codimension-2 subspace has origin degree about `N/2`,
  while a high-codimension linear code can have origin degree `1`.
* **Fourier bias, additive energy, and Chevalley–Warning / Ax–Katz.** These
  control the size or the F₂ distribution of `Z(h)`. The certificate is an
  F₃ moment condition. A congruence on `|Z(h)|` does not determine whether
  the origin row lies in the F₃ evaluation span. The mixed-characteristic
  gap is the same one recorded in Wave 50: the `{0,1}`-lift of a low-degree
  binary polynomial need not have small ternary degree.
* **Random `μ`.** If the moment map `F₃^Z → F₃^{dim}` is surjective, a
  random kernel vector has `μ(0) ≠ 0` with probability `2/3`. This produces
  certificates for unstructured large `Z`. It does not produce a uniform
  lower bound on `o₃(Z(h))` over every degree-`d` polynomial `h`.

The property that decides the method is therefore the minimum origin degree

```
o₃^min(N, d) = min { o₃(Z(h)) : deg h ≤ d, h(0) = 0 }.
```

The dual method refutes every degree-`s` partner at this `N` if and only if
`o₃^min(N, d) > 2s`.

## 4. Exact tests at N = 11

The question was whether every high-rank quadratic at `N = 11` admits a
certificate through degree `4`, or whether some high-rank zero set has no
certificate.

### Rank at most 2, exhaustive up to coordinate permutation

Every linear polynomial on 11 bits was checked: 2,047 nonzero linear forms,
minimum origin degree `5`, and none with `o₃ ≤ 4`.

Every rank-2 quadratic was checked on one representative of each coordinate
support type, with every linear part. There are 330 types and 675,840
polynomials. Every one admits a certificate through degree 4.

At `N = 10` the same enumeration finds 45 rank-2 polynomials with no
certificate through degree 4, out of 261,120. The complete quadratic `e₂`
is one of them: `o₃(Z(e₂)) = 4` at `N = 10`, and `o₃ = 5` at `N = 11`.

### Ranks 4, 6, 8, 10

Random rejection sampling almost never produces rank 4 at `N = 11`. The
reported samples are therefore constructed as sums of `r/2` hyperbolic
products of independent linear forms, plus a random linear part, and
rejected unless the polar rank is exactly the target.

| polar rank | samples | certificates through degree 4 | missing | min `o₃` | max `o₃` |
|---:|---:|---:|---:|---:|---:|
| 0 | 800 | 800 | 0 | 5 | 10 |
| 2 | 800 | 800 | 0 | 5 | 9 |
| 4 | 800 | 800 | 0 | 5 | 8 |
| 6 | 800 | 800 | 0 | 5 | 8 |
| 8 | 800 | 800 | 0 | 5 | 7 |
| 10 | 800 | 800 | 0 | 5 | 6 |

A separate descent of 37,474 quadratic evaluations at `N = 11`, starting
from `e₂` and from random quadratics, found no example with `o₃ ≤ 4`.
The smallest origin degree seen in every rank class is `5`.

**Answer.** In every exact test performed, every rank-4, rank-6, rank-8 and
rank-10 quadratic at `N = 11` admitted an F₃ null certificate through degree
4. No high-rank gap between the dual method and the separator problem
appeared. This is not an exhaustive theorem for ranks above 2: the rank-4
through rank-10 samples are large but incomplete, and the descent is
heuristic. The rank-2 statement is exhaustive up to coordinate permutation.

The quadratic lower bound already in the repository,
`o₃(Z(h)) ≥ ⌊N/3⌋`, gives only `o₃ ≥ 3` at `N = 11`. The tests sit at `5`,
which is exactly the even-cube value `⌊11/2⌋`.

## 5. Growth of the dual threshold

Let `N_dual(d, s)` be the largest `N` at which some degree-`d` binary
polynomial has `o₃(Z(h)) ≤ 2s`. The dual method can prove `M(d, s) < N`
only for `N > N_dual(d, s)`.

| cell | witness with `o₃ ≤ 2s` | consequence |
|---|---|---|
| `(d, s) = (2, 2)` | `e₂` at `N = 10`, `o₃ = 4` | `N_dual ≥ 10` |
| `(2, 2)` at `N = 11` | exhaustive rank `≤ 2`, and every sampled higher rank, have `o₃ ≥ 5` | no witness found |
| `(2, 3)` | quadratic at `N = 13` with `o₃ = 6` | `N_dual ≥ 13` |
| `(2, 3)` at `N = 14` | 369 hunt evaluations, no `o₃ ≤ 6` | inconclusive |
| `(3, 3)` | `e₁+e₂+e₃` at `N = 20`, `o₃ = 5` | `N_dual ≥ 20` |

The symmetric cubic values are:

| `N` | 8 | 11 | 14 | 16 | 18 | 19 | 20 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `o₃(Z(e₁+e₂+e₃))` | 2 | 2 | 3 | 4 | 4 | 4 | 5 |

Through `N = 20` this family still has `o₃ ≤ 6`, so a degree-6 certificate
does not exist. Wave 24F records a degree-3 pair with this binary polynomial
at `N = 27`, so `o₃ ≤ 6` at `N = 27` as well. The design ceiling for the
same cell is `N ≤ 2³ · 6 + 3 = 51`.

For comparison, `2^d` equals `4`, `8`, `16` at `d = 2, 3, 4`. The dual
threshold is already above `2^d` in the cells measured here, and the cubic
family remains invisible to the degree-6 dual test at `N = 27`.

The complete quadratic grows faster:

| `N` | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `o₃(Z(e₂))` | 4 | 5 | 6 | 7 | 8 | 9 | 10 |

That is `N - 6` on this range. A fixed quadratic therefore acquires
certificates once `N` is large compared with `s`. The base-2 obstruction is
not the quadratic row. It appears when the binary degree grows with `N`.

## 6. The obstruction to α < 2

The repository already contains the universal form of this dual method.
`Design.separator_bound` proves that a degree-`K` ternary separator of
`Z(h)`, for `h` of binary degree at most `d`, forces

```
N ≤ 2^d · K + d.
```

The induction chooses an active point `a`, replaces the separator by the
product `P(x) P(x + a)`, and drops the binary degree by one. Translation
does not raise ternary degree, and the product doubles it. Each binary
degree therefore costs a factor 2. For a weak-OR partner of degree `s`,
`K = 2s`, and

```
N ≤ 2^d · (2s) + d.
```

On the diagonal `s = d` this is `N ≤ 2d · 2^d + d`, base 2. Wave 24F
records the same ceiling as `N ≤ d · (2^{d+1} + 1)` and notes that it
remains `2^{Θ(d)}`.

A matching lower bound on the dual threshold comes from constructions, not
from the dual method. If a degree-`d` pair exists at some `N`, its binary
zero set has `o₃ ≤ 2d`, so `N_dual(d, d) ≥ N`. The symmetric constructions
recorded in Wave 24F and Wave 49 reach `N = 27` at degree 3 and the
Tardos–Barrington product scale on the cells where those pairs are tight.
The dual threshold is therefore squeezed between an exponential construction
scale and the design ceiling. Both ends are base 2.

The concrete family is `h_d = e₁ + ⋯ + e_d`. For `d = 3` its origin degree
stays at most `6` through the measured range and at the `N = 27` pair. No
degree-6 null certificate exists on those zero sets, so the dual method
cannot refute them. Replacing the square `1 - F²` by an arbitrary
degree-`2s` separator does not create a saving: the design induction already
applies to arbitrary separators, and the factor 2 is the cost of that
induction.

High rank does not open a second route. At `N = 11`, rank-10 quadratics had
origin degree between 5 and 6, the same floor as the low-rank minimum.
The hard instances for the exponential problem are the low origin-degree
families of growing binary degree, and those families are exactly where the
certificate fails to exist.

## 7. What is proved, and what the tests showed

**Proved, or cited from the repository.**

* The null-certificate criterion is equivalent to `o₃(Z) > k`.
* A degree-`s` weak-OR partner forces `o₃(Z(h)) ≤ 2s`.
* A coordinate zero subspace of codimension `k` has origin degree `N - k`.
* The design induction gives `N ≤ 2^d · K + d` for every degree-`K`
  separator, hence base 2 for the dual method.
* `quadratic_origin` gives `o₃ ≥ ⌊N/3⌋` for every quadratic, which is far
  above the base-2 scale only because the binary degree is fixed.

**Exact finite checks.**

* Codimension-2 subspaces for `N ≤ 11` all satisfy
  `o₃ ≥ ⌊(N - 1)/2⌋`, and the even-cube embedding meets that value.
  The dual collapsing threshold in this range is `N ≤ 4s + 2`.
* The floor formula fails at codimension 4: the even Hamming subspace at
  `N = 7` has origin degree `1`.
* At `N = 11`, `s = 2`, every rank-2 quadratic and every linear polynomial
  admits a certificate through degree 4. All 4,800 constructed samples of
  ranks `0, 2, 4, 6, 8, 10` do as well. No quadratic with `o₃ ≤ 4` was found.
* At `N = 10`, `e₂` has `o₃ = 4`, so the dual method does not refute that
  cell. This matches the known pair at `N = 10`.
* At `N = 13`, a quadratic with `o₃ = 6` exists, so the `(2, 3)` dual test
  does not refute `N = 13`.
* The cubic `e₁+e₂+e₃` has `o₃ = 5` at `N = 20`, so the `(3, 3)` dual test
  does not refute `N = 20`.

**Not proved.**

* That every quadratic at `N = 11` has `o₃ ≥ 5`. The rank-2 census is
  exhaustive; higher ranks are sampled.
* That `o₃ ≥ ⌊(N - 1)/2⌋` for every codimension-2 subspace at every `N`.
* Any improvement of the Tardos–Barrington exponent.

## 8. Reproduction

```sh
gcc -O3 -march=native -o experiments/wave52b_nullcert/nullcert \
    experiments/wave52b_nullcert/nullcert.c
experiments/wave52b_nullcert/nullcert self
python3 experiments/wave52b_nullcert/verify_nullcert.py controls
experiments/wave52b_nullcert/nullcert rank2 11 4
experiments/wave52b_nullcert/nullcert constrank 11 4 10 800 11
experiments/wave52b_nullcert/nullcert codim 11 2
```

The scan log is `experiments/wave52b_nullcert/data/scans.log`. The
independent decisions for the boundary examples are in
`experiments/wave52b_nullcert/data/verify.log`.
