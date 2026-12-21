# Wave 6C — Full-hypercube Gram baseline, analytic-rank map, adversarial kill

**ADVERSARIAL KILL FOUND**

The full punctured hypercube is a healthy base: for every `N = 8..32` and `K = 1..8`, the isotropic deficiency `Delta_full` is `0` or `1`, never large. The candidate implication “high analytic rank ⇒ `G'` full rank or bounded deficiency” is false. Explicit high-analytic-rank polynomials have isotropic deficiency in the hundreds or thousands while `o(Z(q)) > K`.

No Lean file was added. No pull request.

## Definitions

On the punctured zero set `Z(q) \ {0}`, columns are monomials of degree at most `K`.

* `G'_{S,T} = |{x ≠ 0 : q(x) = 0 and S ∪ T ⊆ supp(x)}| mod 3`
* `rank(E)` is the evaluation rank of those monomials
* `Delta(q, K) = rank(E) - rank(G')`
* `bias(q) = |E_x (-1)^{q(x)}|` and `arank(q) = -log_2(bias(q))`
* `o(Z(q))` is the least `F_3` degree of a polynomial equal to `1` at the origin and `0` on the other zeros

When a stored origin equals `origin_kmax + 1`, the interpolator only certified `o > origin_kmax`.

## Full-cube closed form

On `{0,1}^N \ {0}`, `G'_{S,T} ≡ 2^{N - |S ∪ T|} (mod 3)` for `S ∪ T ≠ ∅`, and `G'_{∅,∅} ≡ 2^N - 1 (mod 3)`.

Let `M = sum_{j=0}^{K} binom(N, j)`.

* If `K < N`, then `rank(E_full) = M`.
* If `K = N`, then `rank(E_full) = 2^N - 1` and `Delta_full = 0`.
* If `K < N`, then `det(G'_full) ≢ 0 (mod 3)` if and only if `M ≢ (-1)^N (mod 3)`.
* In the complementary case `M ≡ (-1)^N (mod 3)` and `K < N`, one has `rank(G'_full) = M - 1` and `Delta_full = 1`.
* The exact determinant is `det(G'_full) ≡ (-1)^{N M} (1 - (-1)^N M) (mod 3)`.

The engine recomputed this formula on 29 cells with `N ≤ 12` and `M ≤ 800`. Independent Gaussian elimination confirmed `(N,K) = (6,1), (6,3), (5,3), (8,2)`. Across the 200 cells `N = 8..32`, `K = 1..8`, the largest deficiency is `1`. There are 69 cells with `K < N` and `Delta_full = 1`.

The full table is `artifacts/fullcube.tsv`.

## Dichotomy map

`N = 12` and `N = 14` include the full requested family list, with Gram ranks through `K = 6`. Larger `N` keep the decisive anchors. Analytic rank `inf` means the function is balanced.

| family | N | arank | o | K | rank(E) | rank(G') | Delta |
|---|---:|---:|---:|---:|---:|---:|---:|
| e123 | 14 | 1.00 | 3 | 3 | 469 | 378 | 91 |
| e123 | 16 | 1.01 | 4 | 4 | 2501 | 1121 | 1380 |
| e123 | 18 | 1.00 | 4 | 4 | 4047 | 3912 | 135 |
| e123 | 20 | 1.00 | timeout | 3 | 1351 | 381 | 970 |
| rand_cubic | 14 | inf | 7 | 6 | 6476 | 6475 | 1 |
| rand_cubic | 16 | 10.00 | 8 | 5 | 6885 | 6884 | 1 |
| rand_cubic | 18 | 10.42 | >6 | 4 | 4048 | 4048 | 0 |
| rand_cubic | 20 | 10.19 | >6 | 3 | 1351 | 1351 | 0 |
| lowcube | 14 | 5.83 | 7 | 6 | 6476 | 6476 | 0 |
| lowcube | 16 | 5.83 | >8 | 5 | 6885 | 6883 | 2 |
| block_bbr | 16 | inf | >8 | 5 | 6885 | 6885 | 0 |
| trace_cubic | 16 | inf | 8 | 5 | 6885 | 6884 | 1 |
| lowrank r=1 | 16 | 0.68 | >8 | 5 | 6769 | 6320 | 449 |
| bent+cubic | 14 | 7.00 | 7 | 6 | 6476 | 6155 | 321 |
| bent+cubic | 16 | 8.00 | 8 | 5 | 6885 | 5606 | 1279 |
| bent+cubic | 18 | 9.00 | >6 | 4 | 4048 | 3122 | 926 |
| bent+cubic | 20 | 10.00 | >6 | 3 | 1351 | 936 | 415 |
| Dickson | 14 | 7.00 | 7 | 6 | 6476 | 5447 | 1029 |
| bent quadratic | 14 | 7.00 | 7 | 6 | 6476 | 5447 | 1029 |
| e2 | 16 | 8.00 | >8 | 5 | 6885 | 2855 | 4030 |
| e2 | 18 | 9.00 | >6 | 4 | 4048 | 970 | 3078 |
| rand_quartic | 16 | 7.42 | 8 | 5 | 6885 | 6884 | 1 |
| rand_quartic | 18 | 10.68 | >6 | 4 | 4048 | 4048 | 0 |

The phase boundary is not a clean analytic-rank cut.

* Low analytic rank covers the symmetric cubic `e123` and the rank-1 cubic sum. Those rows have small origin degree or large deficiency, and they are the structured side.
* Many high-analytic-rank rows do have `Delta ∈ {0,1}`: random cubics, random quartics, the Wave 5B low-cube cubic, and the trace cubic.
* High analytic rank alone does not force that conclusion. Dickson and bent quadratics at `N = 14` have `arank = 7`, `o = 7 > 6`, and `Delta = 1029`. The cubic `bent+cubic` has `arank = 8` at `N = 16`, `o = 8 > 5`, and `Delta = 1279`. The quadratic `e2` at `N = 18` has `arank = 9`, `o > 6 > 4`, and `Delta = 3078`.

So the low-rank side still needs the symmetric or block analysis, and the high-rank side cannot quote analytic rank as a Gram-full-rank theorem.

## Adversarial search

Nine exact degree-3 trials at `N = 14` did not beat `e123` downward. `e123` has `o = 3`, and every searched non-symmetric cubic had `o = 7`. The largest `Delta(q, 3)` among those trials with `o > 3` was `3`.

The kill is the rank certificate above, not a smaller origin degree. The stored separator of `e123` at `N = 16` has degree `4`. The deficiency certificates are the triples `(rank(E), rank(G'), Delta)` in `artifacts/dichotomy.json`.

## Gates and verifier

```
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 1417/1417
TAMPER_REJECTED
```

The BBR gate checks the degree-5 symmetric separator of `e1+e2+e3` at `N = 23`, so `o ≤ 5 ≤ 6`. The sum gate checks that `b = sum x_i` is a degree-1 partner of `e1+e2+e3` at `N = 8`. The verifier recomputes the full-cube formula, brute-forces four small Grams, rebuilds stored biases and rank identities, rechecks the `e123` anchors at `N = 16`, and rejects a corrupted rank and a zeroed separator.

## Replay

```sh
python3 -B experiments/wave6c_dichotomy_adversarial/verify.py
```

## What this does not prove

* Origin degrees marked `> k` are lower bounds from a capped interpolator, not exact values.
* `e123` at `N = 20` has an exact Gram row at `K = 3`, and its origin degree timed out in this wave.
* The adversarial origin search is a short exact sample at `N = 14`, not an exhaustive census through `N = 20`.
* No asymptotic lower bound past `Ω(log N)` was extracted.
