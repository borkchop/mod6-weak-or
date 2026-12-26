# Wave 59B: AG-curve and Riemann-Roch matching-vector families

## Verdict

**CLOSED.** No construction in this wave has matching-vector exponent
`c > 1/2`. No verified family beats the standing comparison curve

```
n=4: 50, n=5: 66, n=6: 126, n=7: 196, n=8: 270, n=9: 390,
n=10: 605, n=11: 960, n=12: 1213, n=13: 2158, n=16: 6188.
```

The largest verified family stored here has size `M = 21`. The best sizes
by compressed dimension stay between `11` and `21` while the standing
sizes run from `50` to `2158`. Direct evaluation on the requested curves
is polynomial-sized, so its DGY exponent is `c = 0`. Subset and
symmetric-power indexing on a curve point-set reduces to the Grolmusz
Johnson scheme on a universe of size `N_q(X)`, which does not improve the
repository constant `c = 0.475` and does not cross `1/2`.

No Lean module is added.

## Setting

A `Z/6Z` matching-vector family of size `M` in dimension `n` is a list of
pairs `(u_i, v_i)` in `(Z/6Z)^n` with

```
<u_i, v_i> ≡ 0 (mod 6),
<u_i, v_j> ≢ 0 (mod 6)    for i ≠ j.
```

The repository normalization of Wall 2 is

```
|F| = exp( (c − o(1)) (log n)^2 / log log n ).
```

The Lean-checked core is `c = 0.475`. The Barrington–Beigel–Rudich
baseline is `c = 0.25`. Wall 2 asks for `c > 1/2`. A polynomial size
formula `M = n^{O(1)}` has exponent `c = 0` in this normalization.

By CRT, a family is equivalent to two zero-pattern matrices
`A_2 ∈ F_2^{M×M}` and `A_3 ∈ F_3^{M×M}` with zero diagonal and
`Z(A_2) ∩ Z(A_3)` equal to the diagonal. After rank compression the
dimension is `n = max(rank_{F_2}(A_2), rank_{F_3}(A_3))`.

The AG proposal replaces Reed-Muller / Grolmusz polynomial evaluation on
`F_2^k` and `F_3^k` by Riemann-Roch evaluation on curves over
`F_{2^r}` and `F_{3^s}`. AG codes beat Reed-Muller bounds because a curve
can have many rational points relative to its genus. Matching vectors ask
for a different tradeoff: large `M` relative to the coordinate dimension
`n`.

## Asymptotic exponent

### Direct curve-point pairing

Index the family by rational points of a curve `X / F_q`. Then

```
M ≤ N_q(X) ≤ q + 1 + 2 g(X) √q.
```

Riemann-Roch gives `ℓ(D) ≥ deg(D) + 1 − g`, with equality for
`deg(D) ≥ 2g − 1`. A nonzero function in `L(D)` has at most `deg(D)`
zeros. In the evaluation model `A(i, j) = f_i(P_j)`, or its trace-down,
the matrix rank is at most the dimension of the function space after
expansion to the prime field.

Two elementary constraints close this lane.

1. For fixed dimension `n` there are only finitely many vectors in
   `(Z/6Z)^n`, so `M` is bounded. A growing point count cannot live in
   bounded dimension.
2. If the dimension grows with the curve, then `M ≤ N_q(X)` is polynomial
   in the field size and the genus. Polynomial size is `c = 0`.

Garcia–Stichtenoth towers attain `N/g → √q − 1`. That improves the
coding-theory ratio `N/g`. It does not produce superpolynomial `M` in the
matching-vector dimension. Level 3 affine counts computed here are `12`,
`72`, and `240` over `F_4`, `F_9`, and `F_16`.

### Riemann-Roch dimension versus zero count

On the Hermitian curve, the monomial basis of `L(m P_∞)` has size
`m − g + 1` for every `m ≥ 2g − 1` checked in this wave. A Model-F row
that vanishes at its own point uses a function of some pole order `m`,
hence has at most `m` zeros and rank at most the expanded RR dimension.
Low pole order keeps `n` small and forces a small matching clique, because
a low-rank Gram over `F_2` or `F_3` has many zeros. High pole order raises
`n` toward the standing regime, where the standing sizes are already
thousands. The zero-count bound does not open a range in which `M` is
superpolynomial in `n`.

### Subset, symmetric-power, and divisor indexing

The only way to make `M` larger than `N_q(X)` is to index by `w`-subsets
or effective divisors, giving `M = C(N_q(X), w)` or a similar binomial.
Two coordinate choices arise.

- If the coordinates are Riemann-Roch sums, or any other statistics living
  in a space of dimension `O(ℓ(D))`, then `n` stays bounded while the
  curve is fixed, so `M` is bounded. Along a tower, if `n` remains
  `O(ℓ(D_m))` and `ℓ(D_m)` grows only polynomially, the same rank
  obstruction that kept the finite cliques near size `20` remains: vectors
  in a small space have many orthogonal pairs.
- If the coordinates are the full linearization of functions of the
  subset, the dimension is the Grolmusz dimension `C(h, ≤ d)` with
  universe size `h = N_q(X)`. The curve supplies one particular integer
  `h`. Grolmusz already optimizes over every universe size. Restricting
  `h` to a curve point-count cannot improve the optimized exponent.

The covering-pair route that converts a Boolean cover into this DGY
constant remains capped by the repository barrier `λ < 2`, hence
`c ≤ 1/2`. Nothing in the AG substitution raises `λ`.

### Higher-dimensional varieties

Hermitian surfaces and Grassmannians have more rational points than the
curves of the same field: `45` and `280` points on the Hermitian surfaces
over `F_4` and `F_9`, `35` and `130` points on `Gr(2,4)` over `F_2` and
`F_3`, and `155` points on `Gr(2,5)` over `F_2`. Linear evaluation on
those varieties is still a polynomial-space evaluation. Reed-Muller
evaluation on `F_q^k` is already the ambient space of the classical
matching-vector constructions. Extra rational points help only if they
enlarge `M` faster than they enlarge `n`. The finite searches below did
not produce that separation.

### Ceiling

Direct AG pairing has exponent `c = 0`. Subset indexing on curve points
has the same asymptotic ceiling as Grolmusz on an abstract universe of
size `N_q(X)`, which in the repository accounting stays at or below the
known `c = 0.475` route and does not cross `1/2`. Riemann-Roch and the
zero-count bound do not reverse either conclusion.

## Curves and Riemann-Roch data

Point counts were recomputed from the defining equations.

| curve | field | genus | `N` | equation |
|---|---|---:|---:|---|
| Hermitian | `F_4` | 1 | 9 | `y^2 + y = x^3` |
| Hermitian | `F_16` | 6 | 65 | `y^4 + y = x^5` |
| Hermitian | `F_9` | 3 | 28 | `y^3 + y = x^4` |
| Suzuki | `F_8` | 14 | 65 | `y^8 + y = x^2(x^8 + x)` |
| Klein quartic | `F_8` | 3 | 24 | `X^3 Y + Y^3 Z + Z^3 X = 0` |
| Norm-trace | `F_9` | 3 | 28 | `y^3 + y = x^4` |
| Norm-trace | `F_27` | 48 | 244 | `y^9 + y^3 + y = x^13` |

Hermitian basis sizes match `ℓ(m P_∞) = m − g + 1` for every tested
`m ≥ 2g − 1`. Model-F traced evaluation matrices all had zero diagonal.
Their ranks stayed between `2` and `5`, and the mean number of zeros per
row was large: `24` on the `64` affine Hermitian points over `F_16` at
pole order `12`, and about `72` on the `243` affine norm-trace points over
`F_27`. Those dense zero patterns are the finite form of the rank
obstruction.

## Finite search, `n = 4..16`

The search paired characteristic-2 and characteristic-3 evaluation
bundles, both by absolute trace and by prime-field expansion. It used
symmetric evaluation kernels, bipartite diagonal repair, Model-F function
rows `A(i, j) = Tr(f_i(P_j))`, and subset Riemann-Roch sums for `w = 2, 3`.
Isotropic pools were paired by repeated random assignment and greedy
clique extraction. Every stored family was rank-compressed to
`n = max(rank_{F_2}, rank_{F_3})` and rechecked by inner products modulo
`6`.

Best verified sizes from this wave:

| `n` | best `M` | standing `M` | construction |
|---:|---:|---:|---|
| 4 | 18 | 50 | Suzuki `w=2` expand paired with Hermitian `F_9` `w=2` trace |
| 5 | 11 | 66 | bipartite Hermitian `F_16` / GS level 3 over `F_9` |
| 6 | 17 | 126 | Klein `w=2` expand paired with Hermitian `F_9` `w=2` trace |
| 7 | 21 | 196 | Klein `w=3` expand paired with Hermitian `F_9` `w=2` expand |
| 8 | 16 | 270 | Hermitian `F_16` / GS level 3 over `F_9`, expanded |
| 9 | 14 | 390 | Suzuki / norm-trace `F_27`, expanded |
| 10 | 16 | 605 | Hermitian `F_16` / norm-trace `F_27`, expanded |
| 11 | 14 | 960 | Suzuki / norm-trace `F_27`, expanded |
| 12 | 20 | 1213 | GS level 3 over `F_16` / norm-trace `F_27`, expanded |
| 13 | 21 | 2158 | GS level 3 over `F_16` / norm-trace `F_27`, expanded |
| 16 | — | 6188 | no family of compressed dimension 16 was stored |

The comparison curve is the standing table named in the wave brief. On
`main`, the stored witnesses include `124` at dimension `6` and `266` at
dimension `8`. The wave families lie below both tables.

Subset pools were large — `231` Klein pairs, `2016` Hermitian `F_16`
pairs, `351` Hermitian `F_9` pairs — but the isotropic subpools had rank
between `2` and `10`. After interlocking, the largest clique had size
`21`. Direct evaluation on `244` norm-trace points likewise collapsed to
families of size at most `21`.

Grolmusz controls on the same universes recover the classical binomial
sizes. For example, the affine Hermitian universe of size `64` with
degree `2` has linearization dimension `2081`. Those families are not
small-dimension records, and they are the ordinary Johnson scheme on an
`h`-set.

## Why the finite sizes stay small

Trace-down of a low-degree Riemann-Roch space produces vectors in a
prime-field space of dimension equal to the number of traced basis
functions, often between `2` and `7`. Expansion raises the dimension by
the field degree and raises the standing target at the same time. In both
modes the Gram matrix of a large isotropic pool has many zeros, so the
interlocking clique cannot approach `50` at dimension `4`, let alone
`6188` at dimension `16`.

This is consistent with the closed extension-field trace-kernel lane:
passing from a prime field to `F_{q}` and tracing back does not by itself
create a denser matching pattern. The curve equations constrain which
evaluation vectors occur, and the constraints did not remove the
orthogonal pairs.

## Replay

```bash
python3 experiments/wave59b/run_wave59b.py
python3 scripts/verify_wave59b.py
```

The verifier reloads the stored families, recomputes every inner product
and both prime-field ranks, recounts the curve points from the equations,
checks the Hermitian Riemann-Roch basis sizes, and rejects a
one-coordinate tamper of every stored family. It does not import the
search modules.

## Still open

Wall 2 remains open. This wave does not give a matching-vector exponent
`c > 1/2`, and it does not give a finite seed that beats the standing
curve and lifts.
