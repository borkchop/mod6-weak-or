# Wave 12C — direct-sum and restriction-contraction of `o(Z(q))`

**KILL** the three amplification laws as universal statements on the locked census.

1. Disjoint balanced splits do **not** obey `o(Z(q)) >= o(Z(q_A)) + o(Z(q_B))`. The inequality fails on 14444 of the enumerated balanced splits. The coordinate max law `o(Z(q)) >= max(o(Z(q_A)), o(Z(q_B)))` held on every split.
2. The face union `U = (Z(q_A) x {0}) U ({0} x Z(q_B))` satisfied `o(U) = max(o(Z(q_A)), o(Z(q_B)))` on every checked split, and never reached the sum. Cross terms do not supply a universal additive gluing bonus.
3. Linear-restriction monotonicity over `F_3` is false: `o(Z(q|_V))` exceeded `o(Z(q))` on 441 sampled subspaces, all on `e1+e2+e3` and `e1+e2+e3 + x_0`. The embedded origin degree of `Z(q) ∩ V` stayed at most `o(Z(q))`; the inflation is the `F_2` coordinate change.
4. One-coordinate restriction dropped `o` by at most 1 on this census. That constant loss does not amplify: on `e1+e2+e3`, killing every degree-3 term requires restricting `N-2` coordinates and sends `o` to 0.

This does not prove `o(Z(q)) = omega(log N)`. No Lean file was added. Do not merge unless requested.

## Definitions

`Z(q) = {x : q(x) = 0}`. `o(Z(q))` is the least degree of an `F_3` separator that is nonzero at the origin and zero on the rest of `Z(q)`.

A balanced split is `[N] = A ⊔ B` with `|A| = |B| = N/2`. Then `q_A = q|_{x_B=0}` and `q_B = q|_{x_A=0}`.

For a linear subspace `V`, `o(Z(q|_V))` is the origin degree of the restricted truth table in `dim V` coordinates. The embedded value is the origin degree of `Z(q) ∩ V` inside `F_2^N`.

Families match Wave 11A at `N = 8, 10, 12, 14`, plus `e1+e2+e3 + x_0`.

## Base origin degrees

| family | N=8 | N=10 | N=12 | N=14 |
|---|---:|---:|---:|---:|
| random cubic | 4 | 5 | 6 | 7 |
| Tr(x^7) | 4 | 5 | 6 | 7 |
| Tr(x^3+x^7) | 4 | 5 | 6 | 7 |
| Dickson | 4 | 5 | 6 | 7 |
| bent+cubic | 4 | 5 | 6 | 7 |
| e1+e2+e3 | 2 | 2 | 3 | 3 |
| e1+e2+e3 + x_0 | 2 | 3 | 3 | 4 |

## Split super-additivity

`gap = o(Z(q)) - (o_A + o_B)`. Negative gap is a super-additivity failure. Splits are exhaustive.

| family | N | o | splits | super fails | min gap | med gap | max gap | face-union checks | U = max half |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 4 | 70 | 8 | -1 | 0 | 1 | 70 | 70 |
| random cubic | 10 | 5 | 252 | 60 | -1 | 0 | 1 | 252 | 252 |
| random cubic | 12 | 6 | 924 | 80 | -1 | 0 | 1 | 924 | 924 |
| random cubic | 14 | 7 | 3432 | 2282 | -2 | -1 | 1 | 40 | 40 |
| Tr(x^7) | 8 | 4 | 70 | 20 | -2 | 0 | 0 | 70 | 70 |
| Tr(x^7) | 10 | 5 | 252 | 0 | 0 | 1 | 2 | 252 | 252 |
| Tr(x^7) | 12 | 6 | 924 | 162 | -2 | 0 | 1 | 924 | 924 |
| Tr(x^7) | 14 | 7 | 3432 | 1422 | -1 | 0 | 1 | 42 | 42 |
| Tr(x^3+x^7) | 8 | 4 | 70 | 8 | -1 | 0 | 1 | 70 | 70 |
| Tr(x^3+x^7) | 10 | 5 | 252 | 30 | -1 | 0 | 1 | 252 | 252 |
| Tr(x^3+x^7) | 12 | 6 | 924 | 46 | -2 | 0 | 0 | 924 | 924 |
| Tr(x^3+x^7) | 14 | 7 | 3432 | 1022 | -1 | 0 | 1 | 41 | 41 |
| Dickson | 8 | 4 | 70 | 64 | -4 | -2 | 0 | 70 | 70 |
| Dickson | 10 | 5 | 252 | 252 | -5 | -3 | -1 | 252 | 252 |
| Dickson | 12 | 6 | 924 | 904 | -6 | -4 | 0 | 924 | 924 |
| Dickson | 14 | 7 | 3432 | 3432 | -7 | -3 | -1 | 33 | 33 |
| bent+cubic | 8 | 4 | 70 | 64 | -4 | -2 | 0 | 70 | 70 |
| bent+cubic | 10 | 5 | 252 | 252 | -5 | -3 | -1 | 252 | 252 |
| bent+cubic | 12 | 6 | 924 | 904 | -6 | -4 | 0 | 924 | 924 |
| bent+cubic | 14 | 7 | 3432 | 3432 | -7 | -3 | -1 | 41 | 41 |
| e1+e2+e3 | 8 | 2 | 70 | 0 | 0 | 0 | 0 | 70 | 70 |
| e1+e2+e3 | 10 | 2 | 252 | 0 | 0 | 0 | 0 | 252 | 252 |
| e1+e2+e3 | 12 | 3 | 924 | 0 | 1 | 1 | 1 | 924 | 924 |
| e1+e2+e3 | 14 | 3 | 3432 | 0 | 1 | 1 | 1 | 32 | 32 |
| e1+e2+e3 + x_0 | 8 | 2 | 70 | 0 | 0 | 0 | 0 | 70 | 70 |
| e1+e2+e3 + x_0 | 10 | 3 | 252 | 0 | 0 | 0 | 0 | 252 | 252 |
| e1+e2+e3 + x_0 | 12 | 3 | 924 | 0 | 0 | 0 | 0 | 924 | 924 |
| e1+e2+e3 + x_0 | 14 | 4 | 3432 | 0 | 1 | 1 | 1 | 32 | 32 |

Worst witness: random cubic at `N=14`, split mask `4581`, `o=7`, `o_A=4`, `o_B=5`, face-union `o=5`.

## Linear subspaces

Samples are the coordinate subspace, up to two structured bases, 28 random bases, and 24 extra hunts for `N<=10` or 8 extra hunts for `N>=12`. `k in {4,6,8,10}` with `k < N`.

On random cubic, both traces, Dickson, and bent+cubic, every sampled intrinsic degree stayed at most `o(Z(q))`. Monotonicity failures occurred only on the two symmetric families:

| family | N | k | o | max intrinsic | mono fails | samples |
|---|---:|---:|---:|---:|---:|---:|
| e1+e2+e3 | 8 | 4 | 2 | 3 | 2 | 54 |
| e1+e2+e3 | 8 | 6 | 2 | 4 | 30 | 54 |
| e1+e2+e3 | 10 | 6 | 2 | 3 | 21 | 55 |
| e1+e2+e3 | 10 | 8 | 2 | 4 | 53 | 54 |
| e1+e2+e3 | 12 | 8 | 3 | 4 | 13 | 38 |
| e1+e2+e3 | 12 | 10 | 3 | 5 | 37 | 38 |
| e1+e2+e3 | 14 | 8 | 3 | 4 | 11 | 39 |
| e1+e2+e3 | 14 | 10 | 3 | 5 | 37 | 38 |
| e1+e2+e3 + x_0 | 8 | 4 | 2 | 3 | 12 | 54 |
| e1+e2+e3 + x_0 | 8 | 6 | 2 | 4 | 51 | 54 |
| e1+e2+e3 + x_0 | 10 | 6 | 3 | 4 | 6 | 55 |
| e1+e2+e3 + x_0 | 10 | 8 | 3 | 5 | 53 | 54 |
| e1+e2+e3 + x_0 | 12 | 6 | 3 | 4 | 3 | 38 |
| e1+e2+e3 + x_0 | 12 | 8 | 3 | 5 | 36 | 38 |
| e1+e2+e3 + x_0 | 12 | 10 | 3 | 6 | 37 | 38 |
| e1+e2+e3 + x_0 | 14 | 8 | 4 | 5 | 2 | 39 |
| e1+e2+e3 + x_0 | 14 | 10 | 4 | 5 | 37 | 38 |

Witness: `e1+e2+e3` at `N=8`, basis `95,99,255,187,72,71`, intrinsic `o=4` against ambient `o=2`, embedded `o=2`.

## Coordinate restriction

Every one-coordinate restriction dropped `o` by 0 or 1. Full `m=1..4` tables are in `artifacts/restrict.tsv`.

Degree-drop thresholds, with the origin degree after one witness restriction that first lowers the `F_2` degree:

| family | N | deg | o | min m some drop | min m all drop | o after | o drop |
|---|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 3 | 4 | 4 | 6 | 2 | 2 |
| random cubic | 10 | 3 | 5 | 5 | 8 | 2 | 3 |
| random cubic | 12 | 3 | 6 | 8 | 10 | 3 | 3 |
| random cubic | 14 | 3 | 7 | 9 | 12 | 4 | 3 |
| Tr(x^7) | 14 | 3 | 7 | 9 | 12 | 3 | 4 |
| Dickson | 14 | 2 | 7 | 7 | 13 | 7 | 0 |
| bent+cubic | 14 | 3 | 7 | 1 | 12 | 7 | 0 |
| e1+e2+e3 | 8 | 3 | 2 | 6 | 6 | 0 | 2 |
| e1+e2+e3 | 10 | 3 | 2 | 8 | 8 | 0 | 2 |
| e1+e2+e3 | 12 | 3 | 3 | 10 | 10 | 0 | 3 |
| e1+e2+e3 | 14 | 3 | 3 | 12 | 12 | 0 | 3 |
| e1+e2+e3 + x_0 | 14 | 3 | 4 | 12 | 12 | 0 | 4 |

Dickson's degree-drop witness leaves the zero polynomial, so the surviving origin degree equals the remaining dimension. bent+cubic drops degree at `m=1` by killing `x_0 x_1 x_2` and keeps `o`. Neither fact restores a super-additive split law.

## Verifier

```sh
python3 -B experiments/wave12c_contraction_amplification/verify.py
```

The verifier rebuilds every family, checks a separator for each base origin degree, recomputes the stored scan, rejects tampering, and runs the BBR and b-sum gates.

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 552/552
```
