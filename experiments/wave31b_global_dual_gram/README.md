# Wave 31B: global dual measures and the mixed character Gram

## Verdict

A global dual measure on `Z(q)`, and the mixed `F_2`–`F_3` character Gram,
do **not** break base 2. No bound `N ≤ C · α^d` with `α < 2` is proved, and
`d = ω(log N)` is not proved. The exact invariant behind the dual is the
`F_3` origin-separator degree of `Z(q)`. On the symmetric family
`q_d = e_1 + ⋯ + e_d` that degree stays at most `2d` out to lengths that
track `2^d`.

```
VERIFIED 25/25
TAMPER_REJECTED
BASE_CRUSHED no
```

Replay:

```
bash experiments/wave31b_global_dual_gram/run_all.sh
```

The standalone checker is `verify.py`. It recomputes the small origin
degrees, the dual moments, the symmetric survival table, and the tamper
rejection. No Lean module is added: the attack did not produce a new
universal bound.

## What was tested

For `q` of degree at most `d` with `q(0) = 0`:

- `A(x) = 1_{q(x)=0}` and `B = 1 - F^2` would force `B` to separate the
  origin from `Z(q) \ {0}`.
- The least `F_3`-degree of such a separator is `o(Z(q))`.
- A dual measure `μ` supported on `Z(q)`, orthogonal over `F_3` to every
  monomial of degree `≤ K`, with `μ(0) ≠ 0`, exists if and only if
  `o(Z(q)) > K`.

The dual is global when its support is spread across `Z(q)`. The stored
certificate for `q = e_1+e_2` at `N = 12` has `o = 5 > 4` and support
size `229` on a zero set of size `2016`. The flat `q = 1 + ∏_{i<2}(1+x_i)`
at `N = 9` has `o = 7` and a dual of support `32` through degree `4`.

Uniform measure on `Z(q)`, and character twists `A(x)(-1)^{a·x}`, almost
never annihilate the low-degree moments. The successful duals are the
full `F_3` left-nullspace measures, not a closed-form character weight.

## Minimum separator degree

The minimum of `o(Z(q))` over **every** degree-`d` polynomial is
`UNKNOWN` at the sizes requested: the space of cubics and quartics is not
exhaustible. The table records the smallest value found, which is an
upper bound on that minimum.

Exact unrestricted origin degree, scanned families, `N = 8..12`:

| `d` | `N` | smallest scanned `o` | family | `2d` | `o ≤ 2d` |
|---:|---:|---:|---|---:|---|
| 2 | 8 | 2 | `e_2` | 4 | yes |
| 2 | 10 | 4 | `e_2`, two-block OR | 4 | yes |
| 2 | 11 | 5 | `e_2` | 4 | no |
| 2 | 12 | 5 | `e_1+e_2` | 4 | no |
| 3 | 8 | 2 | `e_1+e_2+e_3` | 6 | yes |
| 3 | 12 | 3 | `e_1+e_2+e_3` | 6 | yes |
| 4 | 8 | 2 | `e_1+e_4` | 8 | yes |
| 4 | 12 | 2 | `e_1+e_4` | 8 | yes |

Random degree-`d` samples at these sizes have larger origin degree than
the symmetric sums. Reed–Muller flats of codimension `d` have
`o = N-d` on the ranges checked, far above the minimum. Local search at
`N = 11,12` for `d = 2` and at `N = 12` for `d = 3,4` did not find a
smaller origin degree than the symmetric seeds. The `N = 14`, `d = 2`
local search hit the time cap and is `UNKNOWN`.

For fully symmetric `q`, a separator that depends only on Hamming weight
upper-bounds the unrestricted origin degree. That symmetric degree was
computed for `N = 10..30`, and the survival table below extends the same
interpolation through the first crossing.

| `d` | last `N` with symmetric separator degree `≤ 2d` | first `N` above `2d` | `2^d` |
|---:|---:|---:|---:|
| 2 | 10 | 11 | 4 |
| 3 | 27 | 28 | 8 |
| 4 | 44 | 45 | 16 |
| 5 | 53 | 54 | 32 |
| 6 | 62 | 63 | 64 |
| 7 | 119 | 128 | 128 |

At the last surviving `N`, `o(Z(q_d)) ≤ 2d`, so **no** dual measure on
that zero set can be orthogonal to all monomials of degree `≤ 2d` while
keeping nonzero origin mass. The cubic row matches the known unrestricted
value `o = 7` at `N = 28` for `e_1+e_2+e_3`. The degree-4 symmetric pair
already recorded in the repository works at `N = 36` and fails at weight
`37`, while the origin-degree test on the same `q` still permits a
degree-`8` separator through `N = 44`. Origin degree is necessary for a
weak-OR partner and is not sufficient.

## Character Gram

The mixed matrix

```
C[a, S] = ∑_x A(x) (-1)^{a·x} x^S
```

was formed for characters of weight `≤ d` and monomials of degree `≤ 2d`,
at `N = 6,8,9` and `d = 2,3,4`. Singular-value ratios do not separate
`o ≤ 2d` from `o > 2d`: the mean ratio is about `7.5·10^{-3}` on the
separable side and `2.0·10^{-2}` on the three non-separable rows in that
sample. Rank deficiency tracks the structured zero sets, including flats
whose origin degree is already larger than `2d`. Complex cube-root
characters, checked only for `N ≤ 6`, show the same lack of a threshold.

The real least-squares residual of the origin indicator against
degree-`2d` monomials on `Z(q)` vanished on every sampled row with
`o ≤ 2d`, and was positive on the three rows with `o > 2d`. That
agreement is a finite diagnostic. It is not a uniform spectral gap, and
it does not bound `N`.

## The barrier

The global dual succeeds on a single `q` exactly when `o(Z(q)) > 2d`.
The symmetric sums keep `o(Z(q_d)) ≤ 2d` at

```
N = 10, 27, 44, 53, 62, 119
```

for `d = 2..7`. Any ceiling proved only from this dual, or from a Gram
threshold equivalent to it, must lie above those lengths. At `d = 6` and
`d = 7` the surviving lengths are `62` and `119`, within a factor `2` of
`2^d`. That is the base-2 wall for this invariant.

Local cube bounds are often zero on the same zero sets: the weight-`1`
layer is absent, so the origin cube inside `Z(q_d)` is a single point,
while the global origin degree is positive and still at most `2d`. The
global measure is therefore stronger than the empty local cube, and still
too weak to exclude the family before `N` reaches the table above.

The sharpest universal ceilings already on `main` remain the design
bound `N ≤ d(2^{d+1}+1)` and the open flat-weight ceiling
`N ≤ (4/3) d 2^d`. Both have exponential base `2`. This wave does not
improve that base.

## Not claimed

- No value of `α < 2`.
- No proof that `d = ω(log N)`.
- No claim that the scanned minimum equals the minimum over all
  degree-`d` polynomials.
- No new finite `N_max` record.
