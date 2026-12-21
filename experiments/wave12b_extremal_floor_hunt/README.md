# Wave 12B — extremal `o(Z(q))` floor hunt

**ADVANCE, finite symmetric census only.** Among every symmetric mod-2 polynomial of degree at most 3, the unrestricted origin degree on `N = 9..16` is minimized uniquely by `e1+e2+e3`, and that minimum equals `floor(N/4)`: `2,2,3,3,3,3,3,4` at `N = 9..16`. No symmetric cubic on this range beats that floor.

**KILL** the claim that a symmetric zero set reduces unrestricted `o(Z(q))` to the 1D Lucas / symmetric-separator degree. On the locked census, unrestricted `o` is sometimes strictly smaller than `o_sym`. Example: `e2` at `N = 10` has unrestricted `o = 4` and `o_sym = 9`. The 1D number is an upper bound, not the origin degree.

The non-symmetric hunt at `d = 3`, `N = 12,14,16` and `d = 4`, `N = 10,12,14`, and the separator anatomy (`dim_coord`, `dim_disjoint`, minimal `F_3` separator), were not finished before the wall-clock cap. Those questions have no verdict here. Unrestricted origin degrees above `N = 16` were not locked. `o_sym` through `N = 64` is recorded only as a symmetric-separator upper bound, and only on complete slices.

No Lean file was added. Do not merge unless requested.

## Definitions

`Z(q) = {x : q(x) = 0}`. `o(Z(q))` is the least degree of a multilinear `F_3` separator equal to `1` at the origin and `0` on every other zero of `q`.

A symmetric degree-`<= d` polynomial is a sum of a subset of `{e1,...,ed}`. There are `2^d - 1` nonzero such polynomials. The census stores the true `F_2` ANF degree.

`o_sym` is the least degree of a **symmetric** `F_3` separator, computed from binomials `C(w,j) mod 3` on the zero weights. Averaging over `S_N` is not valid over `F_3` once `3` divides `N!`, and the census confirms `o <= o_sym` with occasional strict inequality.

The comparison scale requested by the wave is `N / 2^{floor(log2 d)+1}`. For `d = 3` that scale is `N/4`.

## Unrestricted symmetric floor, `N = 8..16`

Every one of the 63 nonzero symmetric polynomials of degree at most 6 was evaluated exactly.

| d | N | min o | winners | floor(N/4) | N / 2^{floor(log2 d)+1} | sqrt(N) |
|---:|---:|---:|---|---:|---:|---:|
| 2 | 8 | 2 | e2 | 2 | 2.000 | 2.828 |
| 2 | 12 | 5 | e1+e2 | 3 | 3.000 | 3.464 |
| 2 | 16 | 6 | e1+e2 | 4 | 4.000 | 4.000 |
| 3 | 8 | 2 | e2, e1+e2+e3 | 2 | 2.000 | 2.828 |
| 3 | 9 | 2 | e1+e2+e3 | 2 | 2.250 | 3.000 |
| 3 | 10 | 2 | e1+e2+e3 | 2 | 2.500 | 3.162 |
| 3 | 11 | 2 | e1+e2+e3 | 2 | 2.750 | 3.317 |
| 3 | 12 | 3 | e1+e2+e3 | 3 | 3.000 | 3.464 |
| 3 | 13 | 3 | e1+e2+e3 | 3 | 3.250 | 3.606 |
| 3 | 14 | 3 | e1+e2+e3 | 3 | 3.500 | 3.742 |
| 3 | 15 | 3 | e1+e2+e3 | 3 | 3.750 | 3.873 |
| 3 | 16 | 4 | e1+e2+e3 | 4 | 4.000 | 4.000 |
| 4 | 8 | 2 | e2, e1+e2+e3, e1+e4, e3+e4 | 2 | 1.000 | 2.828 |
| 4 | 10 | 2 | e1+e2+e3, e1+e4 | 2 | 1.250 | 3.162 |
| 4 | 12 | 2 | e1+e4 | 3 | 1.500 | 3.464 |
| 4 | 14 | 2 | e1+e4 | 3 | 1.750 | 3.742 |
| 4 | 16 | 4 | e1+e2+e3, e1+e4 | 4 | 2.000 | 4.000 |
| 5 | 8 | 1 | e1+e4+e5 | 2 | 1.000 | 2.828 |
| 5 | 12 | 2 | e1+e4, e1+e4+e5 | 3 | 1.500 | 3.464 |
| 5 | 16 | 2 | e1+e4+e5 | 4 | 2.000 | 4.000 |
| 6 | 8 | 1 | e1+e4+e5, e1+e2+e3+e4+e6 | 2 | 1.000 | 2.828 |
| 6 | 12 | 1 | e1+e2+e3+e4+e6 | 3 | 1.500 | 3.464 |
| 6 | 16 | 2 | e1+e4+e5, e1+e2+e3+e4+e6 | 4 | 2.000 | 4.000 |

On `N = 9..16`, the degree-3 symmetric minimum equals `floor(N/4)` and is strictly larger than `1`. It is not `O(1)` on this range, and it is not yet a test of `sqrt(N)` growth. Degree 4 does beat `floor(N/4)` at `N = 12,13,14`, where `e1+e4` has `o = 2`. At `N = 16` that quartic ties the cubic floor at `o = 4`. Degree 5 and 6 stay at `o = 2` through `N = 16` on `e1+e4+e5` and, for degree 6, also on `e1+e2+e3+e4+e6`.

The full `N = 4..16` table is `artifacts/sym_floor.tsv`. The row-level census is `artifacts/sym_unres.tsv`.

## `o_sym` upper bounds on complete slices through `N = 64`

These numbers are symmetric-separator degrees. They upper-bound unrestricted `o`. They are not unrestricted origin degrees.

| d | N | min o_sym | winners |
|---:|---:|---:|---|
| 3 | 16 | 4 | e1+e2+e3 |
| 3 | 20 | 5 | e1+e2+e3 |
| 3 | 24 | 6 | e1+e2+e3 |
| 3 | 28 | 7 | e1+e2+e3 |
| 3 | 32 | 8 | e1+e2+e3 |
| 3 | 48 | 12 | e1+e2+e3 |
| 3 | 64 | 16 | e1+e2+e3 |
| 4 | 16 | 4 | e1+e2+e3 |
| 4 | 28 | 6 | e1+e2+e3+e4 |
| 4 | 32 | 7 | e1+e2+e3+e4 |
| 4 | 64 | 16 | e1+e2+e3 |
| 6 | 32 | 5 | e1+e2+e3+e4+e5+e6 |
| 6 | 64 | 11 | e1+e2+e3+e4+e6 |

On every complete slice `N = 9..32` and `N = 36,40,48,56,64`, the degree-3 `o_sym` minimum equals `floor(N/4)` and is attained by `e1+e2+e3`. That sawtooth matches `N/4`, which is larger than `sqrt(N)` already at these lengths. Because unrestricted `o` can drop below `o_sym`, this does not prove the unrestricted degree-3 floor past `N = 16`.

The raw scan is incomplete at `N = 33,34,35,37,38,39`. Those lengths are omitted from `artifacts/osym_floor.tsv`.

## What was not locked

* Non-symmetric adversarial search: block sums, quadratic products, linear-times-cubic products, sparse perturbations, and local search.
* Anatomy of a lowest-`o` champion: `|Z|`, `dim_coord`, `dim_disjoint`, and the minimal separator.
* Unrestricted `o` for `N > 16`.
* A completed BBR-indicator table. Weight-mod-4 agrees with `e1+e2+e3` on the census range; later named rows were aborted and are not claimed.

## Replay

```sh
python3 -B experiments/wave12b_extremal_floor_hunt/verify.py
```

The verifier recompiles `engine.cpp`, recomputes every locked unrestricted row and every stored `o_sym` row, rebuilds both floor tables, and checks tamper rejection plus the BBR and b-sum gates.

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 4942/4942
```
