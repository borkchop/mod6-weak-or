# Wave 32A: Gowers uniformity, bias-rank, and the junta dichotomy

This wave tests whether Gowers `U^k` uniformity, Bhowmick–Lovett
regularity, bias-rank decomposition, or a junta-versus-pseudorandom split
beats the current base-2 ceilings

```
N ≤ d · (2^{d+1} + 1)          (Wave 24F / PR #99)
N ≤ (4/3) d · 2^d              (Wave 24G / PR #119, leading term).
```

The target was a universal bound `N ≤ C α^d` with `α < 2`, or
`d = ω(log N)`. Neither bound is proved. No Lean module is added.

Replay:

```
bash experiments/wave32a_gowers_bias_rank/run_all.sh
```

The verifier prints `VERIFIED`, `TAMPER_REJECTED`, and `BASE_CRUSHED no`.

## What was measured

For `d = 2, 3, 4` the engine records bias, Gowers norms, derivative bias,
exact junta support, `F_3` origin degree of `Z(q)`, and the separator
budget `2d`.

| family | `d` | `N` | bias | junta | origin degree | `2d` |
|---|---:|---:|---:|---:|---:|---:|
| two-block witness | 2 | 10 | −0.50 | 10 | 4 | 4 |
| random quadratic | 2 | 10 | ≈ 0 | 10 | 5 | 4 |
| monomial junta `x0 x1` | 2 | 10 | 0.50 | 2 | ≥ 7 | 4 |
| symmetric `e1+e2+e3` | 3 | 12 | −0.52 | 12 | 3 | 6 |
| random cubic | 3 | 12 | ≈ 0 | 12 | 6 | 6 |
| monomial junta of degree 3 | 3 | 10 | 0.75 | 3 | ≥ 9 | 6 |
| random quartic | 4 | 12 | ≈ 0 | 12 | 6 | 8 |
| monomial junta of degree 4 | 4 | 10 | 0.875 | 4 | 9 | 8 |

Random cubics of seed 1 still admit a degree-6 origin separator at
`N = 13`, and do not admit one at `N = 14`. Two further seeds at `N = 14`
also fail. Random quartics of two seeds still admit a degree-8 separator
at `N = 14`.

Symmetric origin degrees of `e1+…+ed`, computed from weights, are

| `d` | `N` | symmetric origin degree | `2d` |
|---:|---:|---:|---:|
| 3 | 27 | 6 | 6 |
| 3 | 28 | 7 | 6 |
| 4 | 36 | 7 | 8 |
| 4 | 37 | 8 | 8 |

The unrestricted origin degree is at most the symmetric value, so the
separator budget alone does not kill the `N = 36` quartic witness.

## Junta branch

If `q` is an exact junta on `J` coordinates and `q(0) = 0`, the
restriction of those coordinates to `0` makes `q` identically zero. Then
`F` alone is nonzero on every nonzero point of an `(N − |J|)`-cube, so
`N − |J| ≤ 2d`.

That argument is real, and it kills the monomial juntas in the table:
at `N = 10`, remaining dimension `8 > 4` for `d = 2` and `7 > 6` for
`d = 3`.

It does not bound the extremal pairs. The two-block `d = 2` witness, the
symmetric cubic, and every random sample tested depend on all `N`
coordinates. The resulting inequality is `N ≤ N + 2d`. Approximate
closeness to a junta is weaker still: after restricting the junta
coordinates, `q` need not vanish, so `F` is not forced to compute OR.

A naive claim that every non-junta satisfies `N ≤ 2^d` is already false
at the recorded witnesses `27 > 8` and `36 > 16`.

## High-rank branch

High rank does change the numbers. Random quadratics at `N = 10` have
origin degree `5 > 4`, so they admit no degree-2 partner, while the
biased two-block witness has origin degree exactly `4`. Random cubics
lose every degree-6 separator at `N = 14`, far below the symmetric
witness `N = 27`.

That is a high-rank versus structured split, not a universal base crush:

* the structured seeds are biased, have large Gowers norms, and keep
  small origin degree while `N` grows;
* high-rank samples at `d = 3, 4` still have origin degree `≤ 2d` through
  `N = 12`, and random quartics still have a degree-8 separator at
  `N = 14`;
* origin degree `≤ 2d` is only a necessary condition for a partner
  `1 − F^2`. Separator existence does not produce a degree-`d` factor
  `F`.

No argument in this wave turns small Gowers norms into
`N ≤ C α^d` with `α < 2` for every degree-`d` polynomial.

## Regularity / bias-rank branch

Kaufman–Lovett / Bhowmick–Lovett regularity says that a low-rank
degree-`d` polynomial is a function of a bounded number of lower-degree
polynomials. The transfer needed here is a weak-OR bound.

If the combining function is a product, `Z(q)` is a union of the factor
zero sets, and a partner for `q` is a partner for each factor. The
extremal seeds are not products. The symmetric cubic is an XOR-type
combination of weight layers, and the two-block witness is an OR of two
parities. A partner for `q` need not be a partner for the factors, and
the origin degree of `Z(q)` can drop rather than rise: the symmetric
cubic at `N = 12` has origin degree `3`, against `6` for a random cubic.

The quantitative parameters also obstruct an induction that preserves
base `< 2`. The number of lower-degree factors depends on the bias
threshold. Driving that threshold low enough for the high-rank branch
makes the factor count large in `d`. Approximation error in the
regularity lemma prevents the exact junta restriction. After
decomposition, the remaining high-rank factors of degree `< d` still
need a base-`< 2` bound that this wave does not prove.

## Exact obstruction

The dichotomy splits into three classes, and only the exact-junta class
is closed.

1. Exact juntas: `N ≤ |J| + 2d`. This class is not extremal.
2. High-rank / far-from-junta: origin degree grows faster than on the
   symmetric seeds, and random cubics already fail at `N = 14`. There is
   still no proof that this class obeys `N ≤ C α^d` with `α < 2` for
   every `d`, and separator existence at `d = 4`, `N = 14` shows that
   high rank alone does not push origin degree above `2d` at that size.
3. Biased, full-support, low-rank seeds: two-block and symmetric
   witnesses. They are neither small juntas nor high-rank. They realize
   `N = 10, 27, 36` and keep origin degree `≤ 2d`. Regularity does not
   convert them into class 1 or class 2 in a way that bounds `N`.

The universal ceiling therefore remains the Wave 24G value with leading
term `(4/3) d 2^d`. The exponential base is still `2`. Tardos–Barrington
`Ω(log N)` is not improved to `ω(log N)`.

## Incomplete searches

A degree-8 origin-separator census for random quartics at `N ≥ 15` was
not finished inside the per-script cap. Those sizes are `UNKNOWN`. They
are not used as evidence for a new universal bound.
