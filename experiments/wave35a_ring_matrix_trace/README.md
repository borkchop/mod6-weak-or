# Wave 35A: ring lifts and matrix-product traces

Verdict: **NO_CAPTURE**. No construction in this wave beats the standing
mod-6 weak-OR records `N = 10` at degree 2, `N = 27` at degree 3, or
`N = 36` at degree 4. No family shows `N(d) = ω(d²)`.

The Barrington–Beigel–Rudich upper bound `d = O(√N)` is unchanged. No Lean
file was added.

## What was attacked

A normalized weak-OR representation is a polynomial whose only Boolean zero
modulo 6 is the origin, with multilinear degree at most `d` after reduction
modulo 2 and modulo 3.

The search covered:

* integer / Hensel lifts through `Z/12Z`, `Z/18Z`, `Z/36Z`, then reduction
  modulo 6;
* Dickson, Chebyshev, and cyclotomic polynomials of linear forms;
* truncated and untruncated traces `Tr(∏ (I + x_i A_i))` over `M_k(Z/6Z)`;
* the same traces for `S_5`, `A_5`, the 4-dimensional standard representation
  of `S_5`, and `SL_2(Z/6Z)`;
* Barrington factors `(1-x_i)I + x_i G_i`;
* a matrix-entry variant of the truncated product.

## Obstructions checked here

Boolean values modulo 6 depend only on coefficients modulo 6. Lifting those
coefficients to `Z/36Z` left every tested value unchanged. Exhaustive
symmetric scans agree:

| `d` | `Z/6Z` | `Z/12Z` | `Z/18Z` | `Z/36Z` |
|---:|---:|---:|---:|---:|
| 1 | 5 | 5 | 5 | 5 |
| 2 | 8 | 8 | 8 | 8 |
| 3 | 27 | 27 | 27 | 27 |
| 4 | 36 | 36 | | |

If every coefficient of degree `> d` is divisible by both 2 and 3, it is
divisible by 6, so the modulo-6 degree is already at most `d`. Ring lifts
do not enlarge the degree-`d` pair space.

A nilpotent matrix over `Z/6Z` is nilpotent modulo 2 and modulo 3, so its
trace is `0 (mod 6)`. Then `Tr(I + A_i) = Tr(I)`, and every weight-1 input
collides with the origin. Exhaustive `2×2` and `3×3` scans, and 4×4
samples, found no nilpotent counter-example.

Degree 2 already has the proved ceiling `N ≤ 14` from
`Wave24f.quadratic_partner_ceiling`. Beating `N = 14` at degree 2 is
impossible. The standing record remains the matching pair at `N = 10`.

## Search maxima

Truncated traces have degree at most `d` by construction. Random and
hill-climb searches stayed well below the records:

| family | `d=2` | `d=3` | `d=4` |
|---|---:|---:|---:|
| random `M_3(Z/6Z)` | 6 | 6 | 6 |
| rank-1 | 6 | 8 | 8 |
| diagonal + strict upper | 6 | 7 | 8 |
| `S_5` permutation | 7 | 7 | 7 |
| `S_5` standard 4-dim | 7 | 7 | 7 |
| `A_5` | 7 | 7 | 7 |
| `SL_2(Z/6Z)` | 6 | 6 | 6 |
| `S_5` group algebra | 6 | 7 | 7 |

Untruncated Barrington traces with exact multilinear degree `≤ d` reached
only `N = 4, 5, 6` at degrees `2, 3, 4`. One untruncated `S_5` trace at
`N = 8` was a weak-OR representation, but its multilinear degrees were
`8` and `7`, so it is not a degree-3 witness. Dickson, Chebyshev, and
cyclotomic symmetric scans stopped at `N ≤ 5`.

At the frontier sizes, truncated traces produced **zero** survivors of the
weight-`≤ 3` filter:

* degree 2, `N = 14`: 0 survivors in more than `10^6` trials;
* degree 3, `N = 28`: 0 survivors;
* degree 4, `N = 37`: 0 survivors.

Hill climbing at degree 2, `N = 11` stalled with more than 200 bad inputs.

## Scaling

For truncated random traces at degree 3, raising the matrix dimension from
2 to 5 did not raise the attained `N`:

| `k` | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|
| max `N` | 7 | 6 | 6 | 6 |

That is the opposite of an `ω(d²)` scaling.

## Replay

```
bash experiments/wave35a_ring_matrix_trace/run.sh
python3 experiments/wave35a_ring_matrix_trace/verify.py
```

The verifier prints `VERIFIED`, `TAMPER_REJECTED`, `BBR_SANITY_OK`, and
`NO_CAPTURE`.
