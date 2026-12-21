# Wave 10B — anatomy of minimal H-gates and constructive castle tests

**KILL** the constructive castle attack on the scanned hard cubics. Duality `o(Z(q)) + d_H(q) = N` holds on all 16 locked rows, so a degree-`D` gate is still exactly a lower bound `o ≥ N-D`. The minimal gates themselves are dense, `F_3`-valued, and not products of the tested linear, monomial, or coordinate-subcube factors. None of the three general constructive algorithms produces `N - ω(log N)` savings, and none matches true `o` on random cubics, `Tr(x^7)`, or `Tr(x^3+x^7)`.

`N = 16` was not locked: each unrestricted `N = 16` cubic interpolation already costs about 31 seconds, and the wrap-up cap stopped the scan after `N = 14`.

No Lean file was added. Do not merge unless requested.

## Duality and locked degrees

| family | N | o | d_H | o+d_H | dim origin subcube | interpolant support | 2^o |
|---|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 4 | 4 | 8 | 2 | 68 | 16 |
| Tr(x^7) | 8 | 4 | 4 | 8 | 1 | 61 | 16 |
| Tr(x^3+x^7) | 8 | 4 | 4 | 8 | 2 | 55 | 16 |
| e1+e2+e3 | 8 | 2 | 6 | 8 | 0 | 10 | 4 |
| random cubic | 10 | 5 | 5 | 10 | 3 | 255 | 32 |
| Tr(x^7) | 10 | 5 | 5 | 10 | 1 | 260 | 32 |
| Tr(x^3+x^7) | 10 | 5 | 5 | 10 | 2 | 262 | 32 |
| e1+e2+e3 | 10 | 2 | 8 | 10 | 0 | 11 | 4 |
| random cubic | 12 | 6 | 6 | 12 | 3 | 1056 | 64 |
| Tr(x^7) | 12 | 6 | 6 | 12 | 4 | 1059 | 64 |
| Tr(x^3+x^7) | 12 | 6 | 6 | 12 | 3 | 1070 | 64 |
| e1+e2+e3 | 12 | 3 | 9 | 12 | 0 | 65 | 8 |
| random cubic | 14 | 7 | 7 | 14 | 4 | 4303 | 128 |
| Tr(x^7) | 14 | 7 | 7 | 14 | 3 | 4302 | 128 |
| Tr(x^3+x^7) | 14 | 7 | 7 | 14 | 3 | 4250 | 128 |
| e1+e2+e3 | 14 | 3 | 11 | 14 | 0 | 92 | 8 |

On every locked row the stored separator and gate multiply to `δ_0`.

## Solution space and support

`V_H(q, D)` is the affine space of degree-`≤ D` gates. At the minimal degree `D = d_H` the space is already large: dimension `22, 117, 477, 1763` on the random cubic at `N = 8, 10, 12, 14`. The interpolant is never unique.

Minimum support was searched inside that space. The reported `min_supp` is an upper bound from exact enumeration when the free dimension is tiny and from sampling plus bounded descent otherwise.

| family | N | dim V_H at d_H | min_supp found | 2^o | interpolant support |
|---|---:|---:|---:|---:|---:|
| random cubic | 8 | 22 | 53 | 16 | 68 |
| Tr(x^7) | 8 | 34 | 54 | 16 | 61 |
| Tr(x^3+x^7) | 8 | 50 | 53 | 16 | 55 |
| e1+e2+e3 | 8 | 62 | 4 | 4 | 10 |
| random cubic | 12 | 477 | 1016 | 64 | 1056 |
| Tr(x^7) | 12 | 437 | 1009 | 64 | 1059 |
| e1+e2+e3 | 12 | 912 | 35 | 8 | 65 |
| random cubic | 14 | 1763 | 4219 | 128 | 4303 |
| Tr(x^7) | 14 | 1715 | 4228 | 128 | 4302 |
| e1+e2+e3 | 14 | 3989 | 53 | 8 | 92 |

On random and trace cubics the min-degree gates are **much larger** than `2^{N-d_H} = 2^o`. They occupy about half of `Z(q)`. Sparse cancellation is not the degree-drop mechanism at `D = d_H`. Support falls toward the `2^K` scale only after the degree budget is relaxed by several degrees.

Every stored min-degree gate takes the value `2`. None is `{0,1}`-valued, none has subcube support, and none peels as a product of coordinate factors `(1-x_i)`.

`e1+e2+e3` is the sparse exception: origin-subcube dimension is `0` at every scanned `N`, while `o = 2,2,3,3`. The zero set contains no positive-dimensional coordinate subcube through the origin, so the Tardos–Barrington extraction sees nothing, yet a dense non-subcube gate of degree `N-o` still exists.

## Factorization

Best degree among the tested product ansatze, compared with exact `d_H`:

| family | N | d_H | best product degree | product ansatz | matches d_H? |
|---|---:|---:|---:|---|---|
| random cubic | 8 | 4 | 5 | F3-linear product | no |
| Tr(x^7) | 8 | 4 | 6 | F3-linear product | no |
| e1+e2+e3 | 8 | 6 | 6 | block local product | yes |
| random cubic | 12 | 6 | 8 | F3-linear product | no |
| Tr(x^7) | 12 | 6 | 8 | origin subcube | no |
| e1+e2+e3 | 12 | 9 | 9 | block local product | yes |
| random cubic | 14 | 7 | 10 | origin subcube | no |
| Tr(x^7) | 14 | 7 | 11 | origin subcube | no |
| e1+e2+e3 | 14 | 11 | 11 | block local product | yes |

`V_H(q, d_H)` contains a block-local product on `e1+e2+e3` because that family is a weight predicate and the consecutive 4-bit blocks interact through the weight modulo 4. The same block product is **not** a gate on any random or trace cubic. Linear and monomial products miss `d_H` on every hard cubic.

## Constructive castle test

Three general algorithms take an arbitrary cubic `q` and emit a gate without solving the unrestricted interpolating system:

1. **origin subcube**: indicator of the largest coordinate subcube through `0` inside `Z(q)`.
2. **F3-linear product**: greedy cover of `{q=1}` by complements of homogeneous `F_3`-linear hyperplanes, then `H = prod (1-ℓ_i^2)`.
3. **monomial product**: greedy cover of `{q=1}` by cylinder events `x^S = 1` with `|S| ≤ 3`, then `H = prod (1-x^S)`.

A fourth diagnostic, block-local interpolation on consecutive 4-bit blocks, is not a general cubic algorithm: it needs a valid global product, which fails off `e1+e2+e3`.

Degree savings `N - deg(H)`:

| family | N | o | dim_subcube | subcube sav | linear sav | monomial sav | block sav |
|---|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 4 | 2 | 2 | **3** | 2 | invalid |
| Tr(x^7) | 8 | 4 | 1 | 1 | **2** | 1 | invalid |
| Tr(x^3+x^7) | 8 | 4 | 2 | 2 | 2 | 2 | invalid |
| e1+e2+e3 | 8 | 2 | 0 | 0 | 0 | 0 | **2** |
| random cubic | 10 | 5 | 3 | 3 | 3 | 3 | invalid |
| Tr(x^7) | 10 | 5 | 1 | 1 | **2** | 0 | invalid |
| Tr(x^3+x^7) | 10 | 5 | 2 | 2 | **3** | 1 | invalid |
| e1+e2+e3 | 10 | 2 | 0 | 0 | 0 | 0 | **2** |
| random cubic | 12 | 6 | 3 | 3 | **4** | 3 | invalid |
| Tr(x^7) | 12 | 6 | 4 | 4 | 4 | 3 | invalid |
| Tr(x^3+x^7) | 12 | 6 | 3 | 3 | 3 | 3 | invalid |
| e1+e2+e3 | 12 | 3 | 0 | 0 | 0 | 0 | **3** |
| random cubic | 14 | 7 | 4 | 4 | 3 | 3 | invalid |
| Tr(x^7) | 14 | 7 | 3 | 3 | 2 | 2 | invalid |
| Tr(x^3+x^7) | 14 | 7 | 3 | 3 | 2 | 2 | invalid |
| e1+e2+e3 | 14 | 3 | 0 | 0 | 0 | 0 | **3** |

Linear products beat coordinate-subcube dimension on five small rows, by one degree. At `N = 14` they fall **behind** the subcube gate on all three hard cubics. Monomial products never beat the subcube gate. On `e1+e2+e3` both general covers collapse to savings `0`, matching the empty origin subcube, while true `o` is `2` or `3`.

The savings stay `O(1)` on this range. Nothing here is an `N - ω(log N)` construction.

## Kill / advance

**KILL** sparse-support H: min-degree gates on random and trace cubics have support far above `2^o`.

**KILL** pure `F_3`-linear hyperplane products as a castle construction: they do not match `d_H`, they collapse on `e1+e2+e3`, and at `N = 14` they lose to the origin subcube.

**KILL** greedy monomial / cylinder products: savings never exceed `dim_subcube`.

**KILL** unrestricted block-local products as a general algorithm: valid and tight on `e1+e2+e3`, invalid on every random and trace cubic.

**ADVANCE, finite anatomy only:** min-degree gates are non-unique, dense, and take the value `2`. Degree drop is a global `F_3` cancellation on `Z(q)`, not a subcube indicator and not a short product of the tested factors. Duality remains the exact certificate language, and it still does not by itself produce a gate of degree `N - ω(log N)`.

## Replay

```sh
python3 -B experiments/wave10b_dh_algebraic_lower_bound/run.py
python3 -B experiments/wave10b_dh_algebraic_lower_bound/verify.py
```

`N = 16` is outside the locked table. Expected verifier tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 96/96
```
