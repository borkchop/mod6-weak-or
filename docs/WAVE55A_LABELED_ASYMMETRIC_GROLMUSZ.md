# Wave 55A: labeled asymmetric Grolmusz

## Verdict

Labeled asymmetric Grolmusz does not give a matching-vector exponent
`c > 1/2`, and no verified family in this wave beats the slice Grolmusz
baseline at the same dimension.

Two ceilings are exact.

- If the `F_2` coordinates see only `F_2`-labels and the `F_3` coordinates
  see only `F_3`-labels, and the field polynomials depend on the two
  agreement counts, then each polynomial must vanish at the slice weight
  `w` and be nonzero at every smaller agreement count. That predicate has
  binomial degree `w`. The resulting dimension is large enough that the
  family size is polynomial in the dimension, so `c = 0`.
- Raw `Z/6Z`-labeled coordinates can use the classical covering degrees.
  The extra label entropy is `w log 6 = O(w)`. In the Grolmusz scaling
  `log M` is already `Θ(w log D)`, so the entropy changes the repository
  constant `c` by `o(1)`. The coordinate factor `6^{O(D)}` is likewise
  lower order in `log n`. The computed constants stay below the unlabeled
  slice constants and below `1/2`.

The finite gates agree. Every fully checked valid family has off-diagonal
residues in `{1,3,4}`, survives a one-coordinate tamper, and has size far
below the slice baseline at its own dimension. No Lean module is added.

## Setting

A family member is a pair `(X, phi)` with `X` a `w`-subset of `[m]` and
`phi: X -> Z/6Z`. Under `Z/6Z ~= F_2 x F_3`, write `phi = (phi2, phi3)`.
The repository normalization is

```
|F| = exp( (c - o(1)) (log n)^2 / log log n ).
```

The brief also asks for the literal ratio `log(M) / sqrt(n log n)`. Every
family constructed here has `log M = O((log n)^2)`, so that literal ratio
tends to `0`. The wall `c > 1/2` is the repository constant above.

The slice baseline at dimension `n` is the largest classical slice family
`C(h, w)` whose monomial dimension `C(h, <= D)` is at most `n` and whose
covering modulus exceeds `w`. Standing comparison sizes quoted for this
wave are `n=6: 126`, `n=7: 196`, `n=8: 270`, `n=16: 6188`. The current
`main` records are `124`, `196`, `266`, and `6188`. Every labeled family
checked here has dimension at least `167`, so none of them is a candidate
at those four dimensions.

## Agreement counts

For two labeled sets define

```
t2 = |{x in X cap Y : phi2(x) = psi2(x)}|,
t3 = |{x in X cap Y : phi3(x) = psi3(x)}|,
t6 = |{x in X cap Y : phi(x) = psi(x)}|.
```

On the diagonal, all three equal `w`. If `X != Y`, then each is at most
`|X cap Y| <= w-1`. If `X = Y` but the labels differ, at least one of
`t2`, `t3` is at most `w-1`, and `t6 <= w-1`.

The factored inner product realized here is

```
<u, v> == 3 f2(t2) + 4 f3(t3)  (mod 6).
```

The raw inner product replaces both arguments by the joint count `t6`.

## Factored coordinates

**PROVED.** Suppose `f2` depends only on `t2` and `f3` depends only on
`t3`, and the two label fields can vary independently. The diagonal
requires `f2(w) == 0 (mod 2)` and `f3(w) == 0 (mod 3)`. The same-support
pair with `t2 = w` and `t3 = t < w` is then distinct, and its inner
product vanishes unless `f3(t) != 0`. The symmetric pair forces
`f2(t) != 0` for every `t < w`. Both field polynomials must therefore be
the strict predicates

```
f_p(t) = 0  iff  t = w.
```

**PROVED.** On `{0, ..., w}` the strict predicate is `1 - binom(t, w)`
over `F_2` and over `F_3`. The binomial interpolant is unique, and the
coefficient of `binom(t, w)` is nonzero. The degree is exactly `w`.

**CHECKED.** For every requested pair
`(w, A, B)` with `w in {4,6,8,10}` and
`(A, B) in {(1,2), (3,2), (7,2), (3,8)}`, the classical modulus
polynomials leave at least one same-support type with inner product `0`.
An exhaustive search over all agreement-count coefficient tuples of those
degrees found `0` hits for `w in {4,6}`. Explicit `m = 6`, `w = 4`
families with the separable constraint and with the coupled product
constraint failed on a same-support pair, at both `(1,2)` and `(3,2)`.

The user's sample constraints

```
sum phi(x) == 0 (mod 2),    sum phi(x)^2 == 0 (mod 3)
```

are separable: the first depends on the `F_2` labels and the second on
the `F_3` labels. They reduce the number of labelings and do not remove
the collision. The nonseparable tests
`sum phi2(x) phi3(x) == 0 (mod 3)` and equal parity of the two label sums
still realize colliding same-support types on the checked instances.

**CHECKED.** The strict construction with feature degree `w` is a valid
matching family. At `m = 6`, `w = 4`, the separable instance has
`M = 3960` in dimension `2382`, against a slice baseline of `10,424,128`.
The realized residues are `{1,3,4}`.

**PROVED (strict factored ceiling).** Degree `w` includes the monomials
of size `w`, so

```
n >= C(m, w) * 3^w,    M <= C(m, w) * 6^w.
```

Also `n >= 3^w`, hence `w = O(log n)` and `M <= n * 2^w = n^{O(1)}`.
The repository constant is `c = 0`. Along the balanced sequence
`h = D^3`, `w = 2^a 3^b - 1`, the computed ratio `log M / log n` stays
between `1.09` and `1.18`, and the repository proxy falls from `0.036`
to `0.00003`.

The only low-degree factored escape found here is the locked alphabet
`{0,1}`. Then `t2 = t3 = t6`, the classical covering degrees apply, and
the entropy is only `2^w`. Those families are valid and still lose to
the slice baseline. At `m = 6`, `w = 4`, `(A, B) = (1, 2)`, the locked
factored family has `M = 240` in dimension `167`, while the slice
baseline at dimension `167` is `6188`.

## Raw coordinates

Raw coordinates are `Z/6Z`-labeled monomials of size at most `A` on the
`F_2` block and at most `B` on the `F_3` block. Their inner product
computes the classical covering combination of the joint count `t6`.
The family is matching whenever that combination vanishes at `w` and is
nonzero on `{0, ..., w-1}`.

**CHECKED.** The raw type certificate holds for every requested
`(w, A, B)` except `(A, B) = (1, 2)` with `w >= 6`, where the covering
modulus is `6` and some `t6 < w` collides. Explicit families at `m = 6`,
`w = 4` passed the full Gram check, including every same-support pair:

| constraint | `(A, B)` | `M` | `n` | same-support pairs | slice `M` at that `n` |
|---|---|---:|---:|---:|---:|
| separable | `(1, 2)` | 3960 | 614 | 1,041,480 | 278,256 |
| coupled product | `(1, 2)` | 7290 | 614 | 3,535,650 | 278,256 |
| separable | `(3, 2)` | 3960 | 5474 | 1,041,480 | 91,962,520 |
| locked `{0,1}` | `(1, 2)` | 240 | 614 | 3,600 | 278,256 |

All four have residues in `{1,3,4}`. A one-coordinate perturbation of
each verified family was rejected by the Gram check.

The requested dimension table is dominated by the raw `6^j` factors. At
`m = 20`, `(A, B) = (3, 8)`, the factored dimension is `1,028,483,839`
and the raw dimension is `235,217,597,426`, against unlabeled dimension
`263,950` at degree `8`.

## Rank

Field ranks were computed on the small locked witnesses. The factored
family of size `240` in dimension `167` uses `86` coordinates, with
`F_2`-rank `71` and `F_3`-rank `72`. Any host of those same vectors needs
dimension at least `72`. The slice baseline at dimension `72` is already
`462`, which is larger than `240`. Rank compression of this witness does
not beat the slice baseline. The ranks are diagnostics. They are not a
smaller matching-vector representation.

## Asymptotic comparison

The repository constant was evaluated on the balanced sequence
`h = D^3`, `w = 2^a 3^b - 1`, with raw labeled size `C(h, w) * 6^w`.

| `D` | `w` | unlabeled `c` | raw labeled `c` | optimistic raw `c` | entropy / slice `log M` |
|---:|---:|---:|---:|---:|---:|
| 8 | 35 | 0.298 | 0.260 | 0.447 | 0.502 |
| 8 | 71 | 0.484 | 0.458 | 0.786 | 0.626 |
| 26 | 431 | 0.286 | 0.267 | 0.395 | 0.382 |
| 31 | 863 | 0.368 | 0.352 | 0.514 | 0.396 |
| 80 | 5183 | 0.319 | 0.308 | 0.421 | 0.321 |
| 255 | 62207 | 0.347 | 0.341 | 0.442 | 0.272 |

The optimistic column places the labeled family in the unlabeled
dimension. That placement is not achieved: the raw rank lower bounds
stay far above the unlabeled dimension, and the factored construction
that does compress the alphabet loses the `6^w` entropy. Even the
optimistic proxy is a finite-size effect. Its excess over the unlabeled
constant is

```
w log(6) * log log n / (log n)^2 = O(1 / log D),
```

which tends to `0`. The locked `{0,1}` constants track the unlabeled
constants: `0.346` against `0.347` at `D = 255`.

The literal ratio `log(M) / sqrt(n log n)` is already below `10^{-10}`
at `D = 8` and underflows to `0` at `D = 255`.

## What the dimension does to the entropy

Label entropy contributes `O(w)` to `log M`. The slice contribution is
`Θ(w log(h/w))`. With `h = D^a` and `a > 2`, the slice term carries an
extra factor `log D`. Labels therefore cannot raise the leading constant
`c`. Factored coordinates avoid the raw `6^j` growth only by seeing the
two fields separately, and that separation forces degree `w` and drops
the construction to polynomial size. Locking the labels restores low
degree and simultaneously cuts the entropy from `6^w` to `2^w`.

## Reproduction

```bash
python3 experiments/wave55a/run_wave55a.py
python3 scripts/verify_wave55a.py
```

The verifier reloads `data/wave55a/family_factored_locked01_m6_w4_A1_B2.json`
and `data/wave55a/family_raw_locked01_m6_w4_A1_B2.json`, recomputes every
inner product modulo `6`, checks the raw and factored certificates from
the binomial definitions, and rejects a one-coordinate tamper. It prints
`VERIFIED`, `TAMPER_REJECTED`, `CERTIFICATES_OK`, and `ALL_OK`.

Larger explicit families, including the separable raw families of size
`3960` and the strict factored family of size `3960`, were checked by
the runner's Gram scan and recorded in `data/wave55a/summary.json`.
Instances whose matrix product exceeded the runner budget were decided
by the type certificates, which quantify over every realizable agreement
type rather than by sampling pairs.
