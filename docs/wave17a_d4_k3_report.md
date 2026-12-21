# Wave 17A: `(d = 4, K = 3)` search at `N = 22..28`

## Verdict

The benchmark ratio `N / (d K) = 1.75` was not broken. No verified pair with `N / (d K) > 1.75` was found.

The best verified ratio in this wave is the existing benchmark: `e1 + e4` at `N = 14`, degree `4`, separator degree `2`, ratio `14/8 = 1.75`.

## Convention

The separator convention used here is the one checked by `experiments/coeff_correlation/verify.py`:

- `q` is multilinear over `F2`, `q(0) = 0`, and `deg(q) <= d`.
- `P` is multilinear over `F3`, `P(0) = 1`, and `deg(P) <= K`.
- For every `x != 0`, `q(x) = 0` implies `P(x) = 0`.

This is the origin-separator degree of `Z(q)`. It is the quantity behind the benchmark `N = 14`, `d = 4`, `K = 2`.

## Verified witnesses

`scripts/verify_wave17a.py` loads `experiments/wave17a/witnesses.json` and checks every point of the Boolean cube for each witness with `N <= 18`.

| id | N | d | K | N/(dK) | check |
| --- | ---: | ---: | ---: | ---: | --- |
| `benchmark_e1_plus_e4_n14` | 14 | 4 | 2 | 1.75 | exhaustive `2^14` |
| `twoblock_n16_d4_k3` | 16 | 4 | 3 | 1.333333 | exhaustive `2^16` |
| `mask15_n18_degree5` | 18 | 4 | 5 | 0.9 | exhaustive `2^18` |

Verifier output:

```
VERIFIED 3/3
TAMPER_REJECTED 9/9
BEST_VERIFIED_RATIO 1.750000 id=benchmark_e1_plus_e4_n14 beats_1_75=0
```

The `N = 16` pair is a real degree-4 / degree-3 separator, and its ratio is below `1.75`.

## Symmetric degree-4 census

Every nonzero linear combination of `e1, e2, e3, e4` over `F2` was checked for `N = 22..30` (15 masks, 135 cases). The verifier recomputes a lower bound from:

- a 4-block subset-sum packing inside the zero weights,
- the weight-constant dual,
- the 2-block dual,
- the 3-block dual.

Every one of those 135 cases has proved origin degree at least `4`. So no symmetric degree-4 polynomial reaches `K = 3` for `N = 22..30`.

```
SYMMETRIC_CENSUS N=22..30 masks=15 lower_bound_ge4=135 open=0
```

For `e1+e2+e3+e4` at `N = 18`, the origin degree is exactly `5`:

- degree `3` is impossible (`SEP_NONE`, inconsistency after 93 zeros),
- degree `4` is impossible (`SEP_NONE`, inconsistency after 6007 zeros),
- the symmetric polynomial `1 + 2 e1 + e2 + e3 + 2 e4 + e5` is a separator of degree `5`, checked on all `2^18` points.

`N = 18` is outside the target window `N = 22..28`, and `18/(4*5) = 0.9`.

## 2-block sweep

`scripts/wave17a_blocks.cpp` enumerated every 2-block coefficient mask of degree `<= 4` for partitions `n1 + n2 = N`, `1 <= n1 <= N/2`, and asked whether a block-symmetric `F3` separator of degree `<= 3` exists.

| N | masks tested | hits with block-symmetric K <= 3 |
| ---: | ---: | ---: |
| 18 | 108791 | 0 |
| 19 | 108791 | 0 |
| 20 | 125174 | 0 |
| 21 | 125174 | 0 |
| 22 | 141557 | 0 |
| 23 | 141557 | 0 |
| 24 | 157940 | 0 |
| 25 | 157940 | 0 |
| 26 | 174323 | 0 |
| 27 | 174323 | 0 |
| 28 | 190706 | 0 |
| 29 | 190706 | 0 |
| 30 | 207089 | 0 |

Total: `2004071` masks, `1935040` of degree exactly `4`, `0` hits.

The same program does find block-symmetric hits at smaller `N`: 5 hits at `N = 16`, and 0 hits at `N = 17`. The solver sanity check recovers the known degree-2 separator of `e1+e4` at `N = 14` on blocks `(7, 7)`.

This sweep rules out a block-symmetric degree-3 separator. It does not rule out a separator that is not constant on the two block-weight orbits.

## 3-block additive sweep

The additive family `q = q1 + q2 + q3`, with each `qi` a linear combination of `e1..e4` on its block, was enumerated for every partition `n1 <= n2 <= n3`, `n1 >= 1`, and `N = 18..28`.

Total tested: `2018835`. Hits with block-symmetric `K <= 3`: `0`. Degree-4 hits: `0`.

| N | tested |
| ---: | ---: |
| 18 | 110565 |
| 19 | 122850 |
| 20 | 135135 |
| 21 | 151515 |
| 22 | 163800 |
| 23 | 180180 |
| 24 | 196560 |
| 25 | 212940 |
| 26 | 229320 |
| 27 | 249795 |
| 28 | 266175 |

## Not completed

The time cap stopped the remaining searches. These were not finished, and no claim is made about them:

- 3-block polynomials with pairwise cross terms,
- the mod-36 and mod-72 graded lifts,
- unrestricted separators for every 2-block quartic whose block-symmetric degree is above 3.

## Reproduction

```
g++ -O3 -std=c++17 scripts/wave17a_blocks.cpp -o /tmp/wave17a_blocks
/tmp/wave17a_blocks two 18 30
g++ -O3 -std=c++17 scripts/wave17a_exactk.cpp -o /tmp/wave17a_exactk
/tmp/wave17a_exactk 18 3 15
/tmp/wave17a_exactk 18 4 15
python3 -B scripts/verify_wave17a.py
```
