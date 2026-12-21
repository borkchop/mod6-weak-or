# Wave 8B — mod-3 Walsh equidistribution and the `f_alpha` degree test

**KILL: `deg_alpha(f_alpha) <= K` IS FALSE**

Muse's degree bound fails on exact character cubes. On Dickson at `N = 12`, `K = 3`, every one of the `995` failing characters has `dim ker = 1`, and the unique obstruction map needs `alpha`-degree `5`. On the random cubic at `N = 12`, `K = 2`, the unique-kernel slice needs `alpha`-degree `5`, the failing set has size `1009`, and `{f_alpha}` spans all of `F_3^79`. The observed `D_min` is larger than `K` and smaller than `N`: the map is not degree-`<= K`, and it is not a full-degree function either.

High bias analytic rank does not force mod-3 Walsh equidistribution. Dickson and bent+cubic keep `tv_mean ≈ 0.5` through `N = 16`. Generic cubics with high derivative polar rank do flatten: random-cubic `tv_mean` falls from `0.061` at `N = 10` to `0.005` at `N = 16`, and `p_rand` tracks the random `F_3` Hankel pivot probability near `0.75`.

No Lean file was added. No pull request.

## Definitions

`Z'(q) = Z(q) \ {0}`. For `|U| <= 2K`,

```
W_U(alpha) = sum_{x in Z'(q)} (-1)^{<alpha,x>} x^U  (mod 3).
```

The character Gram is the Hankel matrix `G^(alpha)_{S,T} = W_{S union T}(alpha)`. A character succeeds when `G^(alpha) c = e_empty` is solvable. It fails exactly when a degree-`<= K` polynomial `f_alpha` has `f_alpha(0) = 1` and `G^(alpha) f_alpha = 0`. The stored `f_alpha` is the canonical solution with free variables set to `0`. When `dim ker = 1`, that polynomial is unique.

`tv_max` / `tv_mean` are the maximum and mean total-variation distances of the law of `W_U(alpha)` from `(1/3, 1/3, 1/3)`, over `|U| <= 2K` and `alpha in {0,1}^N`. Walsh tables are exact at every scanned `N`, including `N = 16`, by a Walsh transform of each restricted zero indicator. `p_rand` is exhaustive for `N <= 12` and for `N = 14`, `K = 2`; otherwise it is a fixed-seed sample. `arank(q) = -log_2 |E_x (-1)^{q(x)}|`. The polar column is the median `F_2` polar rank of directional derivatives.

The random baselines use the same `M`. `p_sym` is the pivot probability of an i.i.d. symmetric `F_3` matrix. `p_hankel` draws i.i.d. uniform `W_U` and builds the Hankel Gram.

`D_min` is the least degree of a polynomial map `{0,1}^N -> F_3^M` that matches the canonical `f_alpha` on the failing set `F`. `deg_alpha(1_F)` is the multilinear `F_3` degree of the failing-set indicator. A row is dimensionally vacuous when the degree-`<= K` evaluation matrix on `F` already has rank `|F|`, so every map on `F` interpolates at degree `K`.

## Part 1 — Walsh equidistribution versus `p_rand`

`K = 2` slice. Walsh statistics are exact. `p_rand` is exact except at `N = 16`.

| family | N | arank | polar med | rank(E)/M | tv_max | tv_mean | corr_mean | p_rand | p_hankel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 10 | 6.00 | 8 | 56/56 | 0.214 | 0.061 | 0.033 | 0.759 | 0.773 |
| GL cubic | 10 | 4.42 | 8 | 56/56 | 0.432 | 0.061 | 0.033 | 0.776 | 0.773 |
| lowcube | 10 | inf | 8 | 56/56 | 0.401 | 0.063 | 0.031 | 0.756 | 0.773 |
| bent+cubic | 10 | 5.00 | 2 | 56/56 | 0.589 | 0.403 | 0.116 | 0.712 | 0.773 |
| Dickson | 10 | 5.00 | 0 | 56/56 | 0.589 | 0.434 | 0.118 | 0.765 | 0.773 |
| e2 | 10 | 5.00 | 0 | 56/56 | 0.333 | 0.277 | 0.170 | 0.623 | 0.773 |
| e1+e2+e3 | 10 | 1.00 | 2 | 55/56 | 0.333 | 0.206 | 0.142 | 0.000 | 0.773 |
| `b = sum x_i` | 10 | 1.58 | 4 | 45/56 | 0.612 | 0.402 | 0.359 | 0.945 | 0.773 |
| random cubic | 12 | 7.00 | 10 | 79/79 | 0.186 | 0.052 | 0.017 | 0.754 | 0.748 |
| GL cubic | 12 | 5.42 | 10 | 79/79 | 0.235 | 0.051 | 0.017 | 0.755 | 0.748 |
| Dickson | 12 | 6.00 | 0 | 79/79 | 0.600 | 0.471 | 0.109 | 0.790 | 0.748 |
| bent+cubic | 12 | 6.00 | 2 | 79/79 | 0.600 | 0.447 | 0.107 | 0.773 | 0.748 |
| e2 | 12 | 6.00 | 0 | 79/79 | 0.333 | 0.284 | 0.131 | 1.000 | 0.748 |
| e1+e2+e3 | 12 | 0.96 | 2 | 79/79 | 0.333 | 0.220 | 0.113 | 0.961 | 0.748 |
| random cubic | 14 | 7.42 | 12 | 106/106 | 0.081 | 0.011 | 0.007 | 0.748 | 0.733 |
| GL cubic | 14 | 8.00 | 12 | 106/106 | 0.047 | 0.011 | 0.007 | 0.753 | 0.733 |
| Dickson | 14 | 7.00 | 0 | 106/106 | 0.603 | 0.493 | 0.094 | 0.432 | 0.733 |
| bent+cubic | 14 | 7.00 | 2 | 106/106 | 0.603 | 0.475 | 0.092 | 0.506 | 0.733 |
| random cubic | 16 | 6.83 | 14 | 137/137 | 0.074 | 0.005 | 0.003 | 0.755 | 0.754 |
| GL cubic | 16 | 9.00 | 14 | 137/137 | 0.026 | 0.005 | 0.004 | 0.771 | 0.754 |
| Dickson | 16 | 8.00 | 0 | 137/137 | 0.604 | 0.508 | 0.088 | 0.500 | 0.754 |
| bent+cubic | 16 | 8.00 | 2 | 137/137 | 0.604 | 0.494 | 0.085 | 0.615 | 0.754 |
| e2 | 16 | 8.00 | 0 | 137/137 | 0.333 | 0.295 | 0.109 | 0.630 | 0.754 |
| lowcube | 16 | 5.83 | 12 | 137/137 | 0.524 | 0.417 | 0.372 | 0.932 | 0.754 |
| `b = sum x_i` | 16 | 1.58 | 4 | 120/137 | 0.665 | 0.650 | 0.368 | 0.911 | 0.754 |

The `N = 16` lowcube table is the Wave 5B `N = 14` cubic embedded on the first 14 coordinates, so its Walsh bias is not a 16-variable cubic statistic.

### Critical check

High bias analytic rank does not force `tv_max -> 0`.

* Random and GL cubics have growing derivative polar rank, full evaluation rank, and falling Walsh deviation. At `N = 16`, `K = 2`, random-cubic `tv_mean = 0.005`, mean pairwise `|corr| = 0.003`, and `p_rand = 0.755` against Hankel `0.754` and symmetric `0.755`.
* Dickson and bent+cubic have `arank = N/2` and full evaluation rank, but derivative polar rank stays `0` or `2`. Their `tv_mean` stays between `0.40` and `0.51` from `N = 10` to `N = 16`. Dickson `p_rand` at `N = 14`, `K = 2` is `0.432`, well below the Hankel baseline `0.733`.
* `e2` keeps `tv_max = 1/3` at every scanned `N`. At `N = 12`, `K = 3` its exact density is `1665/4096 ≈ 0.4065`, the same worst density Wave 7A recorded at `K = 5`.
* `e1+e2+e3` at `N = 12`, `K = 2` recovers the Wave 7A density `3938/4096 ≈ 0.961`. Every row with `o <= K` has `p_rand = 0`.

So H1 is a reasonable model for unstructured high-polar-rank cubics, and it is not a consequence of bias analytic rank plus `rank(E) = M`. Even on the equidistributed cubics, `p_rand` landing near the random-matrix pivot probability does not make the obstruction map low-degree in `alpha`.

The `N = 16`, `K = 3` Hankel baseline used only `36` trials and is noisy. The `K = 2` baselines used `800` trials.

## Part 2 — `deg_alpha(f_alpha) <= K`

Exact cubes: every family at `N = 8, 10, 12` and `K = 1, 2, 3`. Sampled `N = 14` rows use `1024` characters at `K = 2` and `384` at `K = 3`.

On the `50` exact rows with `o > K`, a nonempty failing set, a non-vacuous degree-`K` interpolation problem, and `D_min > K`, the degree bound fails. Eight of those rows have `dim ker = 1` on every failing character, so the obstruction is unique.

| instance | N | K | fail | ker1 | rank `{f_alpha}` | M | deg `1_F` | D_min | D_min ker1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dickson | 8 | 2 | 80 | 80 | 22 | 37 | 6 | 4 | 4 |
| Dickson | 12 | 3 | 995 | 995 | 212 | 299 | 12 | 5 | 5 |
| bent+cubic | 12 | 3 | 1122 | 1122 | 298 | 299 | 12 | 6 | 6 |
| e2 | 12 | 1 | 728 | 728 | 13 | 13 | 11 | 5 | 5 |
| random cubic | 12 | 2 | 1009 | 872 | 79 | 79 | 12 | 5 | 5 |
| GL cubic | 12 | 2 | 1003 | 834 | 79 | 79 | 12 | 5 | 5 |
| lowcube | 12 | 2 | 980 | 840 | 79 | 79 | 12 | 5 | 5 |
| e1+e2+e3 | 12 | 2 | 158 | 0 | 66 | 79 | 12 | 4 | — |
| random cubic | 14 | 2 | 245 / 981 | 214 | 106 | 106 | sample | 3 | 3 |

The random-cubic `N = 14` line is a sample. A sample that already needs degree `3` certifies `D_min >= 3 > K`.

### What the counterexample kills

The claim `deg_alpha(f_alpha) <= K` is false. The same tables also kill the full-cube linear-independence count. Wave 7B saw rank `24/24` and `28/28` on small tested families. On the full cube the failing set is much larger than `M`, and `{f_alpha}` cannot be linearly independent. On the random, GL, and low-cube cubics at `N = 12`, `K = 2`, the rank equals `M`: the obstructions span `F_3^M`.

The indicator `1_F` usually has `F_3`-degree `N` or `N-1`. The algebraic facts that survive are full or nearly full span of `{f_alpha}`, high degree of `1_F`, and a `D_min` strictly above `K`. On the random cubic at `N = 8, 10, 12`, the measured unique-kernel degrees are `3, 4, 5`, while `K` is `1, 2, 3`. That is `D_min = K + 2` on these cells, not `D_min ≈ N`.

When `o <= K`, every character fails and the canonical obstruction can collapse to one separator. Those rows are excluded from the kill list. Dimensionally vacuous rows, where `|F|` is at most the degree-`K` evaluation rank, are also excluded: degree `K` interpolation is then automatic.

The unweighted `e1+e2+e3` obstruction at `N = 12`, `K = 2` is again `1 - x_0`, matching Wave 7B.

## Gates and verifier

```
VERIFIED 36/36
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
```

`verify.py` rebuilds the reference tables, recomputes Walsh moments from the definition, rechecks the Wave 7A Dickson `N = 8` density, replays the Dickson `N = 12`, `K = 2` failscan, checks a stored `f_alpha` against `G^(alpha) f = 0`, and rejects a tampered constant coefficient. The BBR gate checks the degree-5 symmetric separator of `e1+e2+e3` at `N = 23`. The sum gate checks that `b = sum x_i` has origin degree at least `floor(N/3)`.

## Replay

```sh
python3 -B experiments/wave8b_mod3_walsh_equidist/run_part1.py
python3 -B experiments/wave8b_mod3_walsh_equidist/run_part2.py
python3 -B experiments/wave8b_mod3_walsh_equidist/verify.py
```

Each script is capped at 180 seconds. Locked tables are `artifacts/part1.json` and `artifacts/part2.json`.

## What this does not prove

* The kill is a finite exact counterexample to `deg_alpha(f_alpha) <= K`. It is not an asymptotic degree lower bound.
* `D_min` is the interpolation degree of the canonical obstruction on `F`. On rows with `dim ker > 1`, a different kernel vector could have lower `alpha`-degree. The unique-kernel rows do not have that ambiguity.
* Sampled `N = 14` degrees are lower bounds for the full failing set when the sample already exceeds degree `K`, and they are inconclusive when the sample interpolates at degree `K`.
* Walsh equidistribution on random cubics is a finite flattening, not a theorem that `tv_max -> 0` for every high-rank `q`.
* No `omega(log N)` origin-degree bound is claimed.
