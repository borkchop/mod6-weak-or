# Wave 6A — Punctured Gram matrix `G' = E^T E`

**WEIGHTED GRAM / PARTIAL**

On high-analytic-rank cubics the evaluation matrix `E` has full column rank for every tested `K < o(Z(q))`, and the isotropic deficiency stays in `{0,1,2}`. The unweighted Gram `G'` often has `det(G') ≠ 0`, but not always: several high-rank rows have `Δ = 1` or `2` and `det(G') = 0`. On those rows a structured weighted Gram `E^T D E` recovered `rank(E)` in every checked case. On low-analytic-rank families — `e1+e2+e3`, elliptic, Dickson, and the weight-divisible-by-3 gate — `Δ` grows into the hundreds or thousands, and `det(G') ≠ 0` almost never holds. The unweighted punctured Gram is therefore not a uniform global certificate of `o_{F_3}(Z(q)) > K`.

No Lean file was added. No pull request.

## What was tested

`Z'(q) = {x ≠ 0 : q(x) = 0}`. Columns of `E` are the multilinear monomials of degree `≤ K`, including the constant. Then

```
G'_{S,T} = |{x in Z'(q) : S ∪ T ⊆ supp(x)}|  (mod 3),
Δ(q,K) = rank_{F_3}(E) - rank_{F_3}(G').
```

`o(Z(q)) > K` if and only if the constant column is outside the span of the nonconstant columns. Full column rank of `E` is sufficient. `rank(G') = M` is also sufficient. A singular `G'` can still certify the same lower bound when `G'y = e_empty` is solvable.

Wave 5B reference truth tables were loaded from `origin/wave5b/door-b-dichotomy-test` (`d75b2ffc`) and cross-checked against `origin/wave5e/union-of-slices-theorem` (`d4522c8a`). Those files include the low-cube cubics at `N = 12, 14`, the GL-twisted cubic at `N = 12`, elliptic rank 6, and `e1+e2+e3`. Wave 5B elliptic and Dickson members are quadratic; the cubic algebraic rows in this scan are `Tr(x^7)`.

The original 18-minute budget was already exhausted by engine bring-up, so the sweep kept the instances that finish exactly and quickly: `N ≤ 16` for the main families, `e1+e2+e3` at `N = 20` for `K ≤ 3` and at `N = 23, 24` for `K ≤ 2`. Full `N = 20` `K = 6` and `N = 28` `K = 7` Gram ranks were not formed.

## Dichotomy

For rows with known `o` and `K < o`:

| class | rows | `rank(E) = M` | `det(G') ≠ 0` | `G'` certifies `o > K` | max `Δ` |
|---|---:|---:|---:|---:|---:|
| low-cube / GL / random / trace | 68 | 68/68 | 40/68 | 52/68 | 2 |
| `e1+e2+e3` | 12 | 12/12 | 2/12 | 8/12 | 970 |
| elliptic | 10 | 10/10 | 0/10 | 7/10 | 1455 |
| Dickson | 10 | 10/10 | 0/10 | 8/10 | 1492 |
| weight ≡ 0 mod 3 | 14 | 0/14 | 0/14 | 10/14 | 586 |

High-rank deficiency is bounded on this scan, but `det(G') ≠ 0` is not reliable even there. Example: the Wave 5B low-cube cubic at `N = 14`, `K = 3` has `rank(E) = M = 470`, `rank(G') = 469`, `Δ = 1`, and `G'` does not certify the constant column. The weighted Gram with a coordinate sign recovered rank 470.

Low-rank deficiency is not bounded. `e1+e2+e3` at `N = 16`, `K = 4` has `M = 2517`, `rank(E) = 2501`, `rank(G') = 1121`, `Δ = 1380`. At `N = 20`, `K = 3`, `Δ = 970`.

Adversarial search at `N = 14`, `K = 4` over six fresh random cubics and one extra low-cube hillclimb found no small origin degree: every instance had `o = 7` and `Δ ≤ 1`.

## Exact table

`(family, N, K, M, rank(E), rank(G'), Δ, o(Z(q)), det(G')≠0)`

| family | N | K | M | rank(E) | rank(G') | Δ | o | det≠0 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| e123_N12 | 12 | 1 | 13 | 13 | 1 | 12 | 3 | 0 |
| e123_N12 | 12 | 2 | 79 | 79 | 55 | 24 | 3 | 0 |
| e123_N12 | 12 | 3 | 299 | 287 | 131 | 156 | 3 | 0 |
| e123_N12 | 12 | 4 | 794 | 716 | 572 | 144 | 3 | 0 |
| e123_N12 | 12 | 5 | 1586 | 991 | 991 | 0 | 3 | 0 |
| e123_N12 | 12 | 6 | 2510 | 991 | 991 | 0 | 3 | 0 |
| e123_N14 | 14 | 1 | 15 | 15 | 15 | 0 | 3 | 1 |
| e123_N14 | 14 | 2 | 106 | 106 | 105 | 1 | 3 | 0 |
| e123_N14 | 14 | 3 | 470 | 469 | 378 | 91 | 3 | 0 |
| e123_N14 | 14 | 4 | 1471 | 1456 | 1365 | 91 | 3 | 0 |
| e123_N14 | 14 | 5 | 3473 | 3094 | 3093 | 1 | 3 | 0 |
| e123_N14 | 14 | 6 | 6476 | 4095 | 4095 | 0 | 3 | 0 |
| e123_N16 | 16 | 1 | 17 | 17 | 16 | 1 | 4 | 0 |
| e123_N16 | 16 | 2 | 137 | 137 | 33 | 104 | 4 | 0 |
| e123_N16 | 16 | 3 | 697 | 697 | 578 | 119 | 4 | 0 |
| e123_N16 | 16 | 4 | 2517 | 2501 | 1121 | 1380 | 4 | 0 |
| e123_N16 | 16 | 5 | 6885 | 6749 | 5369 | 1380 | 4 | 0 |
| e123_N20 | 20 | 1 | 21 | 21 | 1 | 20 | 5 | 0 |
| e123_N20 | 20 | 2 | 211 | 211 | 190 | 21 | 5 | 0 |
| e123_N20 | 20 | 3 | 1351 | 1351 | 381 | 970 | 5 | 0 |
| e123_N23 | 23 | 1 | 24 | 24 | 24 | 0 | 5 | 1 |
| e123_N23 | 23 | 2 | 277 | 277 | 25 | 252 | 5 | 0 |
| e123_N24 | 24 | 1 | 25 | 25 | 25 | 0 | — | 1 |
| e123_N24 | 24 | 2 | 301 | 301 | 49 | 252 | — | 0 |
| elliptic_r6 | 12 | 1 | 13 | 13 | 9 | 4 | 6 | 0 |
| elliptic_r6 | 12 | 2 | 79 | 79 | 49 | 30 | 6 | 0 |
| elliptic_r6 | 12 | 3 | 299 | 299 | 197 | 102 | 6 | 0 |
| elliptic_r6 | 12 | 4 | 794 | 794 | 563 | 231 | 6 | 0 |
| elliptic_r6 | 12 | 5 | 1586 | 1586 | 1343 | 243 | 6 | 0 |
| elliptic_r6 | 12 | 6 | 2510 | 2015 | 2015 | 0 | 6 | 0 |
| elliptic_r8_pad15 | 15 | 1 | 16 | 16 | 7 | 9 | 8 | 0 |
| elliptic_r8_pad15 | 15 | 2 | 121 | 121 | 75 | 46 | 8 | 0 |
| elliptic_r8_pad15 | 15 | 3 | 576 | 576 | 390 | 186 | 8 | 0 |
| elliptic_r8_pad15 | 15 | 4 | 1941 | 1941 | 1318 | 623 | 8 | 0 |
| elliptic_r8_pad15 | 15 | 5 | 4944 | 4944 | 3489 | 1455 | 8 | 0 |
| dickson_r6 | 12 | 1 | 13 | 13 | 6 | 7 | 6 | 0 |
| dickson_r6 | 12 | 2 | 79 | 79 | 54 | 25 | 6 | 0 |
| dickson_r6 | 12 | 3 | 299 | 299 | 184 | 115 | 6 | 0 |
| dickson_r6 | 12 | 4 | 794 | 794 | 569 | 225 | 6 | 0 |
| dickson_r6 | 12 | 5 | 1586 | 1586 | 1315 | 271 | 6 | 0 |
| dickson_r6 | 12 | 6 | 2510 | 2079 | 2079 | 0 | 6 | 0 |
| dickson_r8_pad15 | 15 | 1 | 16 | 16 | 10 | 6 | 8 | 0 |
| dickson_r8_pad15 | 15 | 2 | 121 | 121 | 73 | 48 | 8 | 0 |
| dickson_r8_pad15 | 15 | 3 | 576 | 576 | 395 | 181 | 8 | 0 |
| dickson_r8_pad15 | 15 | 4 | 1941 | 1941 | 1291 | 650 | 8 | 0 |
| dickson_r8_pad15 | 15 | 5 | 4944 | 4944 | 3452 | 1492 | 8 | 0 |
| trace7_N12 | 12 | 1 | 13 | 13 | 12 | 1 | 6 | 0 |
| trace7_N12 | 12 | 2 | 79 | 79 | 78 | 1 | 6 | 0 |
| trace7_N12 | 12 | 3 | 299 | 299 | 299 | 0 | 6 | 1 |
| trace7_N12 | 12 | 4 | 794 | 794 | 793 | 1 | 6 | 0 |
| trace7_N12 | 12 | 5 | 1586 | 1586 | 1586 | 0 | 6 | 1 |
| trace7_N12 | 12 | 6 | 2510 | 2023 | 2023 | 0 | 6 | 0 |
| trace7_N15 | 15 | 1 | 16 | 16 | 15 | 1 | 7 | 0 |
| trace7_N15 | 15 | 2 | 121 | 121 | 121 | 0 | 7 | 1 |
| trace7_N15 | 15 | 3 | 576 | 576 | 576 | 0 | 7 | 1 |
| trace7_N15 | 15 | 4 | 1941 | 1941 | 1941 | 0 | 7 | 1 |
| trace7_N15 | 15 | 5 | 4944 | 4944 | 4944 | 0 | 7 | 1 |
| trace7_N16 | 16 | 1 | 17 | 17 | 16 | 1 | 8 | 0 |
| trace7_N16 | 16 | 2 | 137 | 137 | 137 | 0 | 8 | 1 |
| trace7_N16 | 16 | 3 | 697 | 697 | 696 | 1 | 8 | 0 |
| trace7_N16 | 16 | 4 | 2517 | 2517 | 2517 | 0 | 8 | 1 |
| lowcube_cubic_N12 | 12 | 1 | 13 | 13 | 13 | 0 | 6 | 1 |
| lowcube_cubic_N12 | 12 | 2 | 79 | 79 | 79 | 0 | 6 | 1 |
| lowcube_cubic_N12 | 12 | 3 | 299 | 299 | 298 | 1 | 6 | 0 |
| lowcube_cubic_N12 | 12 | 4 | 794 | 794 | 794 | 0 | 6 | 1 |
| lowcube_cubic_N12 | 12 | 5 | 1586 | 1586 | 1586 | 0 | 6 | 1 |
| lowcube_cubic_N12 | 12 | 6 | 2510 | 2063 | 2063 | 0 | 6 | 0 |
| lowcube_cubic_N14 | 14 | 1 | 15 | 15 | 15 | 0 | 7 | 1 |
| lowcube_cubic_N14 | 14 | 2 | 106 | 106 | 106 | 0 | 7 | 1 |
| lowcube_cubic_N14 | 14 | 3 | 470 | 470 | 469 | 1 | 7 | 0 |
| lowcube_cubic_N14 | 14 | 4 | 1471 | 1471 | 1471 | 0 | 7 | 1 |
| lowcube_cubic_N14 | 14 | 5 | 3473 | 3473 | 3472 | 1 | 7 | 0 |
| lowcube_cubic_N14 | 14 | 6 | 6476 | 6476 | 6476 | 0 | 7 | 1 |
| lowcube_cubic_N16 | 16 | 1 | 17 | 17 | 17 | 0 | 8 | 1 |
| lowcube_cubic_N16 | 16 | 2 | 137 | 137 | 137 | 0 | 8 | 1 |
| lowcube_cubic_N16 | 16 | 3 | 697 | 697 | 696 | 1 | 8 | 0 |
| lowcube_cubic_N16 | 16 | 4 | 2517 | 2517 | 2517 | 0 | 8 | 1 |
| gl_cubic_N12 | 12 | 1 | 13 | 13 | 13 | 0 | 6 | 1 |
| gl_cubic_N12 | 12 | 2 | 79 | 79 | 78 | 1 | 6 | 0 |
| gl_cubic_N12 | 12 | 3 | 299 | 299 | 299 | 0 | 6 | 1 |
| gl_cubic_N12 | 12 | 4 | 794 | 794 | 794 | 0 | 6 | 1 |
| gl_cubic_N12 | 12 | 5 | 1586 | 1586 | 1585 | 1 | 6 | 0 |
| gl_cubic_N12 | 12 | 6 | 2510 | 1999 | 1999 | 0 | 6 | 0 |
| gl_cubic_N16 | 16 | 1 | 17 | 17 | 17 | 0 | 8 | 1 |
| gl_cubic_N16 | 16 | 2 | 137 | 137 | 136 | 1 | 8 | 0 |
| gl_cubic_N16 | 16 | 3 | 697 | 697 | 697 | 0 | 8 | 1 |
| gl_cubic_N16 | 16 | 4 | 2517 | 2517 | 2517 | 0 | 8 | 1 |
| rand_cubic_N12_s1 | 12 | 1 | 13 | 13 | 13 | 0 | 6 | 1 |
| rand_cubic_N12_s1 | 12 | 2 | 79 | 79 | 78 | 1 | 6 | 0 |
| rand_cubic_N12_s1 | 12 | 3 | 299 | 299 | 299 | 0 | 6 | 1 |
| rand_cubic_N12_s1 | 12 | 4 | 794 | 794 | 792 | 2 | 6 | 0 |
| rand_cubic_N12_s1 | 12 | 5 | 1586 | 1586 | 1586 | 0 | 6 | 1 |
| rand_cubic_N12_s1 | 12 | 6 | 2510 | 2039 | 2039 | 0 | 6 | 0 |
| rand_cubic_N14_s1 | 14 | 1 | 15 | 15 | 14 | 1 | 7 | 0 |
| rand_cubic_N14_s1 | 14 | 2 | 106 | 106 | 105 | 1 | 7 | 0 |
| rand_cubic_N14_s1 | 14 | 3 | 470 | 470 | 470 | 0 | 7 | 1 |
| rand_cubic_N14_s1 | 14 | 4 | 1471 | 1471 | 1471 | 0 | 7 | 1 |
| rand_cubic_N14_s1 | 14 | 5 | 3473 | 3473 | 3473 | 0 | 7 | 1 |
| rand_cubic_N14_s1 | 14 | 6 | 6476 | 6476 | 6475 | 1 | 7 | 0 |
| rand_cubic_N16_s1 | 16 | 1 | 17 | 17 | 16 | 1 | 8 | 0 |
| rand_cubic_N16_s1 | 16 | 2 | 137 | 137 | 135 | 2 | 8 | 0 |
| rand_cubic_N16_s1 | 16 | 3 | 697 | 697 | 697 | 0 | 8 | 1 |
| rand_cubic_N16_s1 | 16 | 4 | 2517 | 2517 | 2516 | 1 | 8 | 0 |
| rand_cubic_N16_s1 | 16 | 5 | 6885 | 6885 | 6884 | 1 | 8 | 0 |
| rand_cubic_N16_s2 | 16 | 1 | 17 | 17 | 17 | 0 | 8 | 1 |
| rand_cubic_N16_s2 | 16 | 2 | 137 | 137 | 137 | 0 | 8 | 1 |
| rand_cubic_N16_s2 | 16 | 3 | 697 | 697 | 696 | 1 | 8 | 0 |
| rand_cubic_N16_s2 | 16 | 4 | 2517 | 2517 | 2515 | 2 | 8 | 0 |
| rand_cubic_N16_s3 | 16 | 1 | 17 | 17 | 16 | 1 | 8 | 0 |
| rand_cubic_N16_s3 | 16 | 2 | 137 | 137 | 137 | 0 | 8 | 1 |
| rand_cubic_N16_s3 | 16 | 3 | 697 | 697 | 697 | 0 | 8 | 1 |
| rand_cubic_N16_s3 | 16 | 4 | 2517 | 2517 | 2517 | 0 | 8 | 1 |
| bsum_N9 | 9 | 1 | 10 | 9 | 1 | 8 | 7 | 0 |
| bsum_N9 | 9 | 2 | 46 | 36 | 28 | 8 | 7 | 0 |
| bsum_N9 | 9 | 3 | 130 | 85 | 85 | 0 | 7 | 0 |
| bsum_N9 | 9 | 4 | 256 | 134 | 127 | 7 | 7 | 0 |
| bsum_N12 | 12 | 1 | 13 | 12 | 2 | 10 | 10 | 0 |
| bsum_N12 | 12 | 2 | 79 | 66 | 56 | 10 | 10 | 0 |
| bsum_N12 | 12 | 3 | 299 | 221 | 221 | 0 | 10 | 0 |
| bsum_N12 | 12 | 4 | 794 | 507 | 366 | 141 | 10 | 0 |
| bsum_N12 | 12 | 5 | 1586 | 858 | 717 | 141 | 10 | 0 |
| bsum_N15 | 15 | 1 | 16 | 15 | 1 | 14 | 13 | 0 |
| bsum_N15 | 15 | 2 | 121 | 105 | 91 | 14 | 13 | 0 |
| bsum_N15 | 15 | 3 | 576 | 456 | 456 | 0 | 13 | 0 |
| bsum_N15 | 15 | 4 | 1941 | 1380 | 794 | 586 | 13 | 0 |
| bsum_N15 | 15 | 5 | 4944 | 3108 | 2522 | 586 | 13 | 0 |

`e123_N24` origin degree was not recomputed in this sweep. The BBR gate uses the explicit separators below.

## Gates

`e1+e2+e3` has a symmetric separator of degree 5 at `N = 23` and degree 6 at `N = 27`. At `N = 28` there is no symmetric separator of degree `≤ 6`, a degree-7 symmetric separator exists, and seven disjoint 4-blocks form a zero cube, so the unrestricted origin degree crosses `2d = 6` only at `N = 28`.

On `Z(b) = {x : 3 divides |x|}` the exact origin degrees are `7, 10, 13` at `N = 9, 12, 15`, all at least `floor(N/3)+1`. The Gram certificate never claimed `o > K` on a row where a separator of degree `K` exists.

Verifier output:

```
VERIFIED 87/87
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
```

## Recommendation for Muse

Do not use `det(G') ≠ 0` as a global lower-bound engine. The high-rank branch is still live: `Δ ≤ 2` on every tested high-rank row with `K < o`, and a coordinate-sign weight repaired every checked deficient high-rank Gram. The low-rank branch is not repaired by the unweighted punctured Gram: `e1+e2+e3`, elliptic, Dickson, and the mod-3 weight gate all produce large isotropic deficiency, so a global proof still needs a separate argument on that side, or a weighted Gram whose deficiency can be bounded independently of analytic rank.

## Replay

```sh
python3 -B experiments/wave6a_punctured_gram/run_scan.py
python3 -B experiments/wave6a_punctured_gram/finish_scan.py
python3 -B experiments/wave6a_punctured_gram/verify.py
```

The stored table is `artifacts/results.tsv`.
