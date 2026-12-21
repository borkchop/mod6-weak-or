# Wave 7A — Random and low-weight character success probability

**PROBABILISTIC EXISTENCE ALIVE (p_rand >= c > 0)**

On every completed row with `o(Z(q)) > K`, a working character exists, and a uniform random `alpha` succeeds with positive frequency. The worst exact density is `p_rand = 1665/4096 ≈ 0.4065` on the quadratic `e2` at `N = 12`, `K = 5`. The worst sampled density is `28/48 ≈ 0.583` on `e1+e2+e3` at `N = 23`, `K = 3`. The largest observed minimum certifying weight is `w_min = 5` on that same `N = 23` row. Full rank of `G^(alpha)` is not required and often fails.

No Lean file was added. No pull request.

## Definitions

`Z'(q) = Z(q) \ {0}`. For `alpha in {0,1}^N`,

```
G^(alpha)_{S,T} = sum_{x in Z'(q)} (-1)^{<alpha,x>} x^S x^T   (mod 3).
```

A success is solvability of `G^(alpha) c = e_empty (mod 3)`. The dual is `mu(x) = (-1)^{<alpha,x>} Q_c(x)`. Then `p_rand` is the fraction of tested characters that succeed, `p_full` is the fraction with `rank(G^(alpha)) = M`, and `Delta(alpha) = rank(E) - rank(G^(alpha))`.

`N <= 12` rows except `bsum N=12 K=9` are exhaustive over all `2^N` characters. Larger rows use a fixed-seed uniform sample plus Hamming shells.

## Completed table

| family | N | K | exh | samples | p_rand | p_full | Delta min/med/max | w_min |
|---|---:|---:|---|---:|---:|---:|---|---:|
| Dickson | 8 | 3 | yes | 256 | 0.758 | 0.098 | 0 / 7 / 20 | 0 |
| elliptic | 8 | 3 | yes | 256 | 0.660 | 0.070 | 0 / 4 / 14 | 0 |
| e1+e2+e3 | 12 | 2 | yes | 4096 | 0.961 | 0.467 | 0 / 39 / 58 | 3 |
| Dickson | 12 | 5 | yes | 4096 | 0.908 | 0.145 | 0 / 73 / 271 | 0 |
| elliptic | 12 | 5 | yes | 4096 | 0.967 | 0.148 | 0 / 61 / 243 | 0 |
| e2 | 12 | 5 | yes | 4096 | **0.406** | 0.000 | 12 / 174 / 429 | 0 |
| b = sum x_i | 9 | 6 | yes | 512 | 1.000 | 0.000 | 0 / 0 / 0 | 0 |
| b = sum x_i | 12 | 5 | yes | 4096 | 1.000 | 0.000 | 42 / 245 / 507 | 0 |
| b = sum x_i | 12 | 9 | no | 128 | 1.000 | 0.000 | 0 / 0 / 0 | 0 |
| e1+e2+e3 | 14 | 2 | no | 256 | 1.000 | 0.000 | 1 / 55 / 77 | 0 |
| e2 | 14 | 5 | no | 64 | 1.000 | 0.000 | 136 / 194 / 465 | 0 |
| e2 | 14 | 6 | no | 24 | 1.000 | 0.000 | 377 / 682.5 / 995 | 0 |
| Dickson | 14 | 6 | yes-sample | 32 | 0.813 | 0.063 | 0 / 232 / 351 | 0 |
| bent+cubic | 14 | 5 | no | 64 | 0.875 | 0.297 | 0 / 24 / 195 | 0 |
| bent+cubic | 14 | 6 | no | 24 | 0.958 | 0.125 | 0 / 159 / 359 | 0 |
| lowcube | 14 | 6 | no | 16 | 0.813 | 0.688 | 0 / 0 / 2 | 0 |
| random cubic | 14 | 6 | no | 16 | 0.813 | 0.625 | 0 / 0 / 2 | 0 |
| trace cubic | 14 | 6 | no | 16 | 0.750 | 0.688 | 0 / 0 / 1 | 0 |
| e1+e2+e3 | 16 | 3 | no | 256 | 1.000 | 0.000 | 28 / 454 / 456 | 0 |
| bent+cubic | 16 | 4 | no | 64 | 0.719 | 0.641 | 0 / 0 / 46 | 0 |
| bent+cubic | 16 | 5 | no | 16 | 0.750 | 0.438 | 0 / 1 / 191 | 0 |
| e2 | 16 | 4 | no | 64 | 0.766 | 0.000 | 274 / 516 / 559 | 0 |
| e2 | 16 | 5 | no | 12 | 0.833 | 0.000 | 679 / 760 / 966 | 0 |
| lowcube | 16 | 4 | no | 64 | 0.984 | 0.109 | 0 / 1364 / 1368 | 0 |
| lowcube | 16 | 5 | no | 12 | 1.000 | 0.167 | 0 / 3002 / 3002 | 1 |
| random cubic | 16 | 4 | no | 64 | 0.672 | 0.547 | 0 / 0 / 2 | 0 |
| random cubic | 16 | 5 | no | 12 | 0.917 | 0.833 | 0 / 0 / 2 | 0 |
| trace cubic | 16 | 4 | no | 64 | 0.859 | 0.734 | 0 / 0 / 2 | 0 |
| trace cubic | 16 | 5 | no | 8 | 1.000 | 0.875 | 0 / 0 / 2 | 1 |
| e1+e2+e3 | 20 | 3 | no | 128 | 0.820 | 0.000 | 1 / 501 / 968 | 0 |
| e1+e2+e3 | 20 | 4 | no | 8 | 0.750 | 0.000 | 820 / 936.5 / 3875 | 0 |
| e1+e2+e3 | 23 | 3 | no | 48 | 0.583 | 0.000 | 242 / 252 / 254 | **5** |

`e1+e2+e3` at `N = 23`, `K = 4` did not finish inside the wrap-up cap: evaluation rank timed out, and the Gram-only retry was stopped. Wave 6B already stored a character dual on that row.

## Shell structure

The density is not a flat Chevalley–Warning constant, and low weight is not a uniform rescue.

* `e2` at `N = 12`, `K = 5` is the exact worst case. Weights `0,1,2` and `7..12` succeed on every character; weights `3,4,5,6` succeed on none. Unweighted `alpha = 0` still works, so `w_min = 0`, but a random character of weight 3 through 6 fails.
* `e1+e2+e3` at `N = 12`, `K = 2` fails for every character of weight `0,1,2` and `10,11,12`, and succeeds for every character of weight `3..9`. Here `w_min = 3`.
* `e1+e2+e3` at `N = 23`, `K = 3` fails for the unweighted Gram and for every coordinate character. The first sampled success has weight 5. High shells near weight 22 and 23 also fail. Random density stays `0.583`.
* Dickson at `N = 12`, `K = 5` has exact `p_rand ≈ 0.908`, but weights 11 and 12 fail completely.

So the Wave 6C killers do not make successful characters exponentially rare. They do make some Hamming shells empty.

## Sharpest statement for Muse

**Character-density certificate, finite form.** Let `q` be one of the tested polynomials and let `K < o_{F_3}(Z(q))`. Then there exists `alpha in {0,1}^N` such that `G^(alpha) c = e_empty (mod 3)` is solvable, and the stored dual `mu(x) = (-1)^{<alpha,x>} Q_c(x)` proves `o > K` with no flat extraction. On this scan the success probability of a uniform random character stayed at least `0.406`, including the exact `e2`, Dickson, elliptic, and `e1+e2+e3` rows.

This is not yet an `omega(log N)` theorem. The scan does not prove that `p_rand(q,K)` stays bounded away from 0 for every cubic as `N` grows, and it does not prove that `w_min(q,K)` stays `O(1)` or `O(log N)`. The remaining obstruction is asymptotic: the worst exact density already dropped to `0.406` on `e2` at `N = 12`, and the BBR cubic at `N = 23` needs weight at least 5 on the tested shells.

## Gates and verifier

```
VERIFIED 107/107
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
```

The verifier rebuilds reference truth tables, recomputes every stored dual from `mu(x) = (-1)^{<alpha,x>} Q_c(x)`, rejects a one-coefficient tamper, rechecks the exhaustive Dickson `N = 8` density, checks the degree-5 symmetric separator of `e1+e2+e3` at `N = 23`, and checks that `b = sum x_i` has origin degree at least `floor(N/3)` at `N = 9, 12`.

## Replay

```sh
python3 -B experiments/wave7a_random_char_prob/verify.py
```

The locked table is `artifacts/locked_summary.json`. Source sweeps are the `artifacts/*.json` files named in `verify.py`.
