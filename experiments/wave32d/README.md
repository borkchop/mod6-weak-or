# Wave 32D: recursive composition and tensor-twist search

## Verdict

**NO CAPTURE.** No recursive or tensor-twist law with branching exponent
`log(N1/N0) / log(d1/d0) > 2` was found, and no composition of small gadgets
produced `bad = 0` at `d = 3, N ≥ 28`, `d = 4, N ≥ 37`, `d = 5, N ≥ 54`,
`d = 6, N ≥ 67`, or `d = 7, N ≥ 78`.

The Barrington–Beigel–Rudich exponent remains `2`: `d = O(√N)`. No Lean file
was added.

The standalone verifier is

```bash
python3 -B experiments/wave32d/verify.py
```

It checks `q(0)=0`, `F(0)=0`, degree, and `bad = 0` on the calibration
witnesses, rejects four tampers, and prints `VERIFIED`, `TAMPER_REJECTED`,
and `TARGET_WITNESS none`.

## Why BBR stays at exponent 2

The symmetric construction uses one weight `w = ∑ x_i`. With
`d2 = 2^a − 1` and `d3 = 3^b − 1`, the covered length is
`N = 2^a · 3^b − 1`, so `N = Θ(d^2)`. BBR also proved that every symmetric
polynomial needs degree `Ω(√N)`. Any improvement therefore has to be
non-symmetric.

The verifier recomputes the BBR pairs at `N = 35, 71, 215, 431`, the
degree-3 pair at `N = 27`, and the degree-2 pairing at `N = 10`.

## Searches

Each engine pass was capped at 170 seconds.

| Search | Coverage | Outcome |
|---|---|---|
| 2D row/column grids, `N ≤ 24` | 756 full-cube checks | 124 pairs, largest `N = 16`. The only `N > d^2` hit is `N = 10`, `d ≤ 3`, below the standing records. |
| 2D grids at `N = 28`, degree `≤ 3` | 4 shapes, full cube | Every degree-`≤ 3` mode has an explicit common zero. |
| 3D line sums, `s = 2, 3` | full cube | Line-sum modes fail. The only survivors are ordinary total-weight BBR pairs. |
| 3D line sums, `s = 4`, `N = 64` | 400000 samples per mode, plus every weight-1 input | Every line-sum mode produced a common zero. Exhaustive `2^64` checking is `UNKNOWN`. The only mode not rejected by sampling is total-weight BBR at `a = 3`, `b = 2`, degree `≤ 8`, whose BBR capacity is `71`. |
| Alternating-prime block composition | `N ≤ 24`, full cube | Inner parities plus an outer `G2` leave common zeros once the blocks are large enough to matter. |
| Nested pair-10 composition | full cube, exact ANF degree | Sum and parity nests fail. The OR nest has `bad = 0` but ternary degree `8` on `N = 20`. |
| Square combiner `u^2 + 5v^2 + uv` | exact on `N = 20`; degree certificates on `N = 37, 54` | Two pair-10 gadgets give `N = 20`, degree `4`. Degree-3 plus pair-10 gives a semantic weak-OR on `N = 37` of degree at least `6`. Two degree-3 gadgets give `N = 54` of degree at least `6`, below the degree-6 ceiling `66`. |
| Square-combiner tree | `N = 10 · 2^L`, degree `2^{L+1}` | Branching exponent `1`, worse than BBR. |
| Weighted-sum statistics | `N ≤ 18` | Zero-sets that survive do not beat the BBR capacity at the same statistic degree. The statistic degree is not a polynomial-degree certificate. |
| `Z/6Z` matching vectors, `m = 6`, `M = 116` | full Gram matrix | Family verified. `log M / log m ≈ 2.653`, and `m = 16`, `M = 6188` gives `≈ 3.149`. These ratios are not weak-OR exponents. |
| Tensor twists | Kronecker, mixed, CRT lift, factor-5 twist, concatenations, `{1,5}`-restricted subfamily | Every tested tensor left off-diagonal inner products equal to `0`. A matched coordinate forces the Kronecker product to vanish. |
| Power tensor `u_i ⊗ u_i` | full `M = 116` | Matching is preserved, size stays `116`, dimension grows from `6` to `36`. |
| S-decoding maps | all `31` nonempty `S ⊆ {1,2,3,4,5}`, first `32` vectors | Every map has a weight-1 or weight-2 common zero. |
| Finite extensions of the `N = 27` pair | full cube at `N = 28` | Unused bit, parity bit, and symmetric cubic all have `bad > 0`. |

## Degree certificates

The square combiner vanishes on `Z/6Z × Z/6Z` only at `(0,0)`, so it
composes weak-OR gadgets. Composition does not cancel degree:

* monomial `{0,1,2,3,4,5}` of the `N = 37` composition has ternary
  Möbius coefficient `2`;
* monomial mask `939524103` of the `N = 54` composition has binary
  Möbius coefficient `1`.

A degree-3 polynomial has multilinear square of degree at most `6`, so
these compositions have degree exactly `6`. That is past the targets
`d = 4, N = 37` and `d = 5, N = 54`.

## Replay

```bash
bash experiments/wave32d/run_all.sh
```

## Unknown

The `4 × 4 × 4` cube was not enumerated. Sample rejection of the line-sum
modes is recorded above. That incomplete exhaustive check is `UNKNOWN` and
is not a capture.
