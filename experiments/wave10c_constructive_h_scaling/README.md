# Wave 10C — non-subspace gap and constructive H-gate scaling

**VERDICT: ADVANCE the finite gap `o(Z(q)) - dim_coord(q)` on random/trace cubics. KILL Families 1 and 3 as constructions that beat `dim_coord`. Family 2 equality-block gates beat `dim_coord` on those cubics, but the constructed lower bound stays at `4,5,5,5` for `N=10,12,14,16` and does not yet show scaling past `O(log N)` beyond this range. `N=18,20,24,28` were not locked.**

No Lean file was added. No pull request was merged.

## Definitions

`Z(q) = {x : q(x) = 0}`. Degrees are multilinear degrees over `F_3`.

* `o(Z(q))` is the least degree of a separator `P` with `P(0) = 1` and `P = 0` on `Z(q) \ {0}`. Every locked row stores an exact separator.
* `dim_coord(q)` is the largest coordinate subcube in `Z(q)` obtained by setting a set of variables to `0`. Equivalently, it is the maximum independent set of the ANF hypergraph of `q`. Every locked row is exact.
* `dim_disjoint(q)` is the largest number of nonempty pairwise disjoint blocks whose constant-on-blocks subspace, with unused variables `0`, lies in `Z(q)`. Every locked row is exact. The equality-block gate
  `H = prod_{unused} (1-x_j) * prod_blocks prod_{j ≠ rep} (1 - x_rep - x_j)`
  has degree `N - dim_disjoint` and is a valid H-gate, so `o >= dim_disjoint`.
* `dim_F2_linear(q)` is the largest arbitrary `F_2`-linear subspace in `Z(q)`. Exact at `N=10`. At `N=12,14,16` the stored value is a certified lower bound from a timed search (`exact=0`). Overlapping linear subspaces still do not lower-bound `o`: `e1+e2+e3` has linear dimension at least `5` at `N=12` while `o=3`.

Wave 7C duality `o + d_H = N` is used only as bookkeeping: a verified H-gate of degree `d` certifies `o >= N-d`.

Families match Wave 8B/9B. The `N=16` random cubic is the Wave 9B table. Trace cubics use the Wave 9B field polynomials.

## Gap table

`lin` is exact at `N=10` and a lower bound afterwards. `gap_c = o - dim_coord`, `gap_d = o - dim_disjoint`.

| family | N | o | dim_coord | dim_disjoint | dim_F2_linear | gap_c | gap_d | Fam1 `N-d_H` | Fam2 `N-d_H` | Fam3 `N-d_H` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 10 | 5 | 3 | 4 | 4 | 2 | 1 | 3 | 4 | 2 |
| Tr(x^7) | 10 | 5 | 1 | 4 | 5 | 4 | 1 | 3 | 4 | 1 |
| Tr(x^3+x^7) | 10 | 5 | 2 | 4 | 5 | 3 | 1 | 3 | 4 | 3 |
| Dickson | 10 | 5 | 5 | 5 | >=5 | 0 | 0 | 5 | 5 | 5 |
| bent+cubic | 10 | 5 | 5 | 5 | >=5 | 0 | 0 | 5 | 5 | 5 |
| e1+e2+e3 | 10 | 2 | 0 | 2 | 4 | 2 | 0 | 2 | 2 | 0 |
| random cubic | 12 | 6 | 3 | 5 | >=5 | 3 | 1 | 4 | 5 | 4 |
| Tr(x^7) | 12 | 6 | 4 | 4 | >=6 | 2 | 2 | 4 | 4 | 1 |
| Tr(x^3+x^7) | 12 | 6 | 3 | 5 | >=6 | 3 | 1 | 3 | 5 | 3 |
| Dickson | 12 | 6 | 6 | 6 | >=6 | 0 | 0 | 6 | 6 | 6 |
| bent+cubic | 12 | 6 | 6 | 6 | >=6 | 0 | 0 | 6 | 6 | 6 |
| e1+e2+e3 | 12 | 3 | 0 | 3 | >=5 | 3 | 0 | 2 | 3 | 0 |
| random cubic | 14 | 7 | 4 | 5 | >=6 | 3 | 2 | 4 | 5 | 3 |
| Tr(x^7) | 14 | 7 | 3 | 5 | >=6 | 4 | 2 | 4 | 5 | 2 |
| Tr(x^3+x^7) | 14 | 7 | 3 | 5 | >=6 | 4 | 2 | 4 | 5 | 1 |
| Dickson | 14 | 7 | 7 | 7 | >=7 | 0 | 0 | 7 | 7 | 7 |
| bent+cubic | 14 | 7 | 7 | 7 | >=7 | 0 | 0 | 7 | 7 | 7 |
| e1+e2+e3 | 14 | 3 | 0 | 3 | >=6 | 3 | 0 | 2 | 3 | 0 |
| random cubic | 16 | 8 | 4 | 5 | >=6 | 4 | 3 | 4 | 5 | 3 |
| Tr(x^7) | 16 | 8 | 3 | 5 | >=6 | 5 | 3 | 3 | 5 | 2 |
| Tr(x^3+x^7) | 16 | 8 | 3 | 5 | >=6 | 5 | 3 | 3 | 5 | 2 |
| Dickson | 16 | 8 | 8 | 8 | >=8 | 0 | 0 | 8 | 8 | 8 |
| bent+cubic | 16 | 8 | 8 | 8 | >=8 | 0 | 0 | 8 | 8 | 8 |
| e1+e2+e3 | 16 | 4 | 0 | 4 | >=8 | 4 | 0 | 2 | 4 | 2 |

On random cubic, `o - dim_coord` is `2,3,3,4` at `N=10,12,14,16`. On `Tr(x^7)` it is `4,2,4,5`. On `Tr(x^3+x^7)` it is `3,3,4,5`. The coordinate dimension stays between `1` and `4`, while `o` tracks `N/2` on these balanced cubics. That is a true non-subcube gap, and it is larger at `N=16` than at `N=10`.

`dim_disjoint` is strictly larger than `dim_coord` on every random/trace row except `Tr(x^7)` at `N=12`. The residual `o - dim_disjoint` is `1,1,2,3` on random cubic and `1,2,2,3` on both trace families. Disjoint blocks explain part of `o`, and a growing remainder is still unexplained by blocks.

Dickson and bent+cubic have `o = dim_coord = dim_disjoint = N/2`. There is no non-subcube gap on those two families.

`e1+e2+e3` has `dim_coord = 0` and `o = dim_disjoint = floor(N/4)` on these lengths. The linear lower bounds sit strictly above `o`.

## Constructive families

**Family 1 (F_3-linear hyperplane products).** `H = prod (1 - l_i(x)^2)`. The search includes the coordinate gate, so Family 1 always recovers at least `dim_coord` when that gate is found. On random cubic the constructed lower bound equals `dim_coord` at `N=10,14,16` and beats it by `1` only at `N=12`. On `Tr(x^7)` it equals `dim_coord` at `N=12,16`. **KILL** Family 1 as a method that beats `dim_coord` with growing margin.

**Family 2 (disjoint-block local annihilators).** The equality-block gate from the exact `dim_disjoint` witness is valid on every locked row and matches `dim_disjoint`. On random cubic it gives `o >= 4,5,5,5` against `dim_coord = 3,3,4,4`. On `Tr(x^7)` it gives `4,4,5,5` against `1,4,3,3`. This beats `dim_coord` on the high-polar-rank cubics. The constructed bound is flat from `N=12` to `N=16`, so this wave does **not** certify Family 2 scaling faster than `O(log N)` beyond the finite table. **ADVANCE, finite range only.**

**Family 3 (coupled / mod-3 lifts).** The tested lifts are the `F_3` ANF sum, `1-q`, weight mod 3, random quadratics, and a greedy product of pair XOR / equality / AND factors. The best constructed lower bound stays at or below `dim_coord` on random cubic at `N=14,16` and on both traces at `N=12,14,16`. **KILL** Family 3 on the scanned rows.

## Kill / advance gate

* The non-subcube gap `o - dim_coord` is real and larger at `N=16` than at `N=10` on random cubic and both traces.
* Family 2 constructs valid H-gates that beat `dim_coord` on those families through `N=16`.
* Families 1 and 3 do not beat `dim_coord` with a growing margin.
* No `omega(log N)` constructive lower bound is claimed. `N=18,20,24,28` were stopped at the wall-clock cap.

## Replay

```sh
python3 -B experiments/wave10c_constructive_h_scaling/verify.py
```

Expected tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 24/24
```

The verifier rebuilds every locked truth table, rechecks coordinate / disjoint / linear witnesses, separators, and stored H-gates, and rejects a tampered gate. It does not restart the exhaustive searches.
