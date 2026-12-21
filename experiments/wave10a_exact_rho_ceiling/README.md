# Wave 10A — exact rho ceiling and Z/6Z exponential sums

**VERDICT: do not kill the balanced-cubic rho bridge. Do not advance a certified global ceiling.** Strong optimization shows that the Wave 9B `K = o-1` cliff was partly a hill-climb artifact, and at `N = 8` it is not a ceiling below `0.50`. No non-separator at `K <= o-1` reached `rho >= 0.80` or `0.85`. On the high-polar-rank cubics at `N = 12, 14`, searched `max rho` at `K = o-1` stays near `0.13–0.25`, while every separator has `rho ≈ 1`. That remaining gap is a search lower bound on the maximum, not a matching upper bound, except at `K = 1` where the maximum is exact.

`N = 16` was not locked. No Lean file was added. No pull request was merged.

## Definitions

`P` is a degree-`<= K` polynomial over `F_3` with `P(0) = 1`. Then `phi_P(x) = P(x)^2 mod 3`, `mu_P = E[phi_P]`, and

```
rho(q, P) = |E[ (-1)^{q(x)} (phi_P(x) - mu_P) ]| / mu_P.
```

The mixed-modulus character is `omega = exp(2 pi i / 3)`, and the locked Z/6Z sum is `|E[ (-1)^{q(x)} omega^{P(x)} ]|`. Origin degree `o` is the least `F_3` degree of a separator with `P(0) = 1`. On every family scanned here, `o = N/2`.

Exact `K = 1` maxima use meet-in-the-middle enumeration of all `3^N` affine polynomials. For `K >= 2` the numbers are champions from multi-restart coordinate ascent, simulated annealing, tabu search, pair flips, zero-hit descent, and projections of a degree-`o` separator. After the search, champions are lifted so that the recorded value at degree `<= K` is at least the value found at every lower degree.

## Exact `K = 1` ceiling

These maxima are exhaustive.

| family | N=8 rho | N=10 rho | N=12 rho | N=14 rho | N=14 absE |
|---|---:|---:|---:|---:|---:|
| random cubic | 0.1847 | 0.0990 | 0.0578 | 0.0302 | 0.0306 |
| Tr(x^7) | 0.2500 | 0.0938 | 0.0530 | 0.0302 | 0.0303 |
| Dickson | 0.1846 | 0.1264 | 0.0834 | 0.0553 | 0.0554 |
| bent+cubic | 0.1449 | 0.0923 | 0.0632 | 0.0417 | 0.0419 |

At `K = 1`, both `rho` and `|E[(-1)^q omega^P]|` fall by about half each time `N` grows by 2, and the champion `mu` stays near `0.50–0.67`.

## Separator values at degree `o`

| family | N | o | mu | rho | absE |
|---|---:|---:|---:|---:|---:|
| random cubic | 8 | 4 | 0.2773 | 0.8781 | 0.3107 |
| Tr(x^7) | 8 | 4 | 0.2344 | 0.9667 | 0.3441 |
| Dickson | 8 | 4 | 0.2891 | 1.0355 | 0.4861 |
| bent+cubic | 8 | 4 | 0.2539 | 1.0317 | 0.4317 |
| random cubic | 10 | 5 | 0.2422 | 0.9763 | 0.3448 |
| Tr(x^7) | 10 | 5 | 0.2402 | 0.9919 | 0.3577 |
| Dickson | 10 | 5 | 0.2578 | 1.0237 | 0.4155 |
| bent+cubic | 10 | 5 | 0.2393 | 1.0231 | 0.3892 |
| random cubic | 12 | 6 | 0.2556 | 1.0059 | 0.3908 |
| Tr(x^7) | 12 | 6 | 0.2664 | 0.9864 | 0.3871 |
| Dickson | 12 | 6 | 0.2568 | 1.0137 | 0.4003 |
| bent+cubic | 12 | 6 | 0.2478 | 1.0137 | 0.3869 |
| random cubic | 14 | 7 | 0.2686 | 1.0054 | 0.4085 |
| Tr(x^7) | 14 | 7 | 0.2610 | 0.9995 | 0.3914 |
| Dickson | 14 | 7 | 0.2589 | 1.0073 | 0.3962 |
| bent+cubic | 14 | 7 | 0.2626 | 1.0073 | 0.4018 |

## Searched `max rho` through degree `o`

`K = 1` is exact. Higher degrees are strong-search champions after monotone lift.

### random cubic

| N | K=1 | K=2 | K=3 | K=4 | K=5 | K=6 | K=7 | sep rho |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.1847 | 0.3581 | 0.5443 | 0.8781 |  |  |  | 0.8781 |
| 10 | 0.0990 | 0.1581 | 0.2144 | 0.3563 | 0.9763 |  |  | 0.9763 |
| 12 | 0.0578 | 0.0767 | 0.0877 | 0.1101 | 0.2494 | 1.0059 |  | 1.0059 |
| 14 | 0.0302 | 0.0326 | 0.0396 | 0.0421 | 0.0483 | 0.1571 | 1.0054 | 1.0054 |

### Tr(x^7)

| N | K=1 | K=2 | K=3 | K=4 | K=5 | K=6 | K=7 | sep rho |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.2500 | 0.3293 | 0.5534 | 0.9667 |  |  |  | 0.9667 |
| 10 | 0.0938 | 0.1635 | 0.2241 | 0.3479 | 0.9919 |  |  | 0.9919 |
| 12 | 0.0530 | 0.0670 | 0.0945 | 0.1225 | 0.2425 | 0.9864 |  | 0.9864 |
| 14 | 0.0302 | 0.0389 | 0.0412 | 0.0506 | 0.0587 | 0.1267 | 0.9995 | 0.9995 |

### Dickson

| N | K=1 | K=2 | K=3 | K=4 | K=5 | K=6 | K=7 | sep rho |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.1846 | 0.5219 | 0.6727 | 1.0355 |  |  |  | 1.0355 |
| 10 | 0.1264 | 0.2549 | 0.2969 | 0.4639 | 1.0237 |  |  | 1.0237 |
| 12 | 0.0834 | 0.3226 | 0.3226 | 0.3226 | 0.3226 | 1.0137 |  | 1.0137 |
| 14 | 0.0553 | 0.1076 | 0.1076 | 0.1415 | 0.1415 | 0.2156 | 1.0073 | 1.0073 |

### bent+cubic

| N | K=1 | K=2 | K=3 | K=4 | K=5 | K=6 | K=7 | sep rho |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.1449 | 0.3632 | 0.6625 | 1.0317 |  |  |  | 1.0317 |
| 10 | 0.0923 | 0.3408 | 0.3408 | 0.4041 | 1.0231 |  |  | 1.0231 |
| 12 | 0.0632 | 0.4978 | 0.4978 | 0.4978 | 0.4978 | 1.0137 |  | 1.0137 |
| 14 | 0.0417 | 0.1493 | 0.1528 | 0.1528 | 0.1528 | 0.1528 | 1.0073 | 1.0073 |

Wave 9B hill-climbed random-cubic `rho` at `K = o-1` was `0.1114` (`N = 12`) and `0.0771` (`N = 14`). The strong-search champions on the same functions are `0.2494` and `0.1571`. The old 20x cliff was therefore not the true maximum.

## `K = o-1` versus the separator, and the 0.50 / 0.80 tests

| family | N | K | searched rho | searched absE | champ mu | sep rho | sep absE | sep mu |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 3 | 0.5443 | 0.3888 | 0.4102 | 0.8781 | 0.3107 | 0.2773 |
| Tr(x^7) | 8 | 3 | 0.5534 | 0.3765 | 0.4023 | 0.9667 | 0.3441 | 0.2344 |
| Dickson | 8 | 3 | 0.6727 | 0.5029 | 0.4609 | 1.0355 | 0.4861 | 0.2891 |
| bent+cubic | 8 | 3 | 0.6625 | 0.5588 | 0.5469 | 1.0317 | 0.4317 | 0.2539 |
| random cubic | 10 | 4 | 0.3563 | 0.2291 | 0.4385 | 0.9763 | 0.3448 | 0.2422 |
| Tr(x^7) | 10 | 4 | 0.3479 | 0.2329 | 0.4463 | 0.9919 | 0.3577 | 0.2402 |
| Dickson | 10 | 4 | 0.4639 | 0.3448 | 0.4785 | 1.0237 | 0.4155 | 0.2578 |
| bent+cubic | 10 | 4 | 0.4041 | 0.3764 | 0.4453 | 1.0231 | 0.3892 | 0.2393 |
| random cubic | 12 | 5 | 0.2494 | 0.1746 | 0.4597 | 1.0059 | 0.3908 | 0.2556 |
| Tr(x^7) | 12 | 5 | 0.2425 | 0.1645 | 0.4590 | 0.9864 | 0.3871 | 0.2664 |
| Dickson | 12 | 5 | 0.3226 | 0.3122 | 0.6433 | 1.0137 | 0.4003 | 0.2568 |
| bent+cubic | 12 | 5 | 0.4978 | 0.4658 | 0.6111 | 1.0137 | 0.3869 | 0.2478 |
| random cubic | 14 | 6 | 0.1571 | 0.1122 | 0.4689 | 1.0054 | 0.4085 | 0.2686 |
| Tr(x^7) | 14 | 6 | 0.1267 | 0.0891 | 0.4688 | 0.9995 | 0.3914 | 0.2610 |
| Dickson | 14 | 6 | 0.2156 | 0.1490 | 0.4496 | 1.0073 | 0.3962 | 0.2589 |
| bent+cubic | 14 | 6 | 0.1528 | 0.1487 | 0.6486 | 1.0073 | 0.4018 | 0.2626 |

- `rho > 0.50` at `K <= o-1`: yes, on every `N = 8` family, and already at Dickson `N = 8`, `K = 2`.
- `rho > 0.80` at `K <= o-1`: not found. The largest non-separator champion is Dickson `N = 8`, `K = 3`, `rho = 0.6727`.
- bent+cubic `N = 12`, `K = 2` reached `rho = 0.4978`, just below `0.50`, and that degree-2 polynomial remains the `K = o-1` champion after lift.

## Z/6Z sum

`|E[(-1)^q omega^P]|` does **not** stay below the separator value for `K < o`. At `N = 8`, every `K = 3` absE champion exceeds the separator absE of the same family. At `N = 12`, bent+cubic already reaches absE `0.4658` at `K = 2`, above its separator value `0.3869`. The sum therefore does not certify a separator gap. The quantity that still jumps at degree `o` is `rho`, together with the drop of `mu_P` from about `0.45–0.65` to about `0.25` and the drop of zero-hits from hundreds or thousands to `0`.

The identity `phi_P = 2/3 - (2/3) Re(omega^P)` held on every stored table. A large Z/6Z correlation with a still-large `mu_P` does not produce `rho` near 1. Separation forces both a large signed correlation and a small support of `phi_P` concentrated on `{q = 1} union {0}`.

## Kill / advance gate

1. **KILL** is not triggered. No genuine non-separator at `K <= o-1` reached `rho >= 0.85`, and the searched maxima on the high-polar-rank cubics fall from `N = 8` to `N = 14` rather than approaching 1.
2. **ADVANCE** of a certified hard ceiling is not justified for `K > 1`. Strong search is incomplete, Z3 timed out on the `N = 8`, `K = 2` threshold query, and `N = 8` already breaks a uniform `max rho <= 0.50` claim.
3. Finite remaining signal: on random cubics and `Tr(x^7)` at `N = 12, 14`, searched `max rho` at `K = o-1` is `0.2494`, `0.2425`, `0.1571`, `0.1267`, against separator `rho ≈ 1`. The obstruction visible in the champions is the failure of degree `o-1` to empty `Z(q)`: champion `mu` stays near `0.46`, and zero-hits stay large.

## What this does not prove

* Except at `K = 1`, the reported maxima are lower bounds.
* `N = 16` was not scanned.
* No `omega(log N)` origin-degree bound is claimed.

## Replay

```sh
python3 -B experiments/wave10a_exact_rho_ceiling/run.py
python3 -B experiments/wave10a_exact_rho_ceiling/verify.py
```

The locked tables are `artifacts/separators.json`, `artifacts/exact_k1.json`, and `artifacts/search.json`.
