# Wave 15D: algebraic non-symmetric origin separators

Branch `wave15d/direct-nonsym-dk-record-breaker`. No Lean. The quantity is the
origin-separator degree `o(Z(q))` used by `experiments/coeff_correlation/verify.py`:

* `q` is multilinear over `F2`, `q(0) = 0`, and `deg(q) = d`.
* `P` is multilinear over `F3`, `P(0) = 1`, and `deg(P) = K`.
* For every nonzero `x` in `{0,1}^N`, `q(x) = 0` implies `P(x) = 0`.

`o(Z(q))` is the least such `K`. The ratio is `N / (d K)`. The symmetric record
to beat is `e1+e4` at `N = 14`, ratio `14 / 8 = 1.75`. The symmetric cubic
floor on this range is `o = floor(N/4)` for `e1+e2+e3`.

The oracle is `scripts/wave15d_f3_oracle.cpp` (packed 2-bit `F3` planes,
AVX2 row updates, `g++ -O3 -mavx2`). Witnesses are checked by the independent
script `scripts/verify_wave15d.py`.

## Verified symmetric separators

Recomputed by the oracle and checked from the algebraic normal forms in
`experiments/wave15d/witnesses.json`.

| family | N | d | o | zeros | N/(d o) |
|---|---:|---:|---:|---:|---:|
| e1+e2+e3 | 9 | 3 | 2 | 136 | 1.500 |
| e1+e2+e3 | 10 | 3 | 2 | 256 | 1.667 |
| e1+e2+e3 | 11 | 3 | 2 | 496 | 1.833 |
| e1+e2+e3 | 12 | 3 | 3 | 992 | 1.333 |
| e1+e2+e3 | 13 | 3 | 3 | 2016 | 1.333 |
| e1+e2+e3 | 14 | 3 | 3 | 4096 | 1.556 |
| e1+e2+e3 | 15 | 3 | 3 | 8256 | 1.667 |
| e1+e2+e3 | 16 | 3 | 4 | 16512 | 1.333 |
| e1+e4 | 12 | 4 | 2 | 2212 | 1.500 |
| e1+e4 | 14 | 4 | 2 | 9544 | 1.750 |
| e1+e4 | 15 | 4 | 3 | 19088 | 1.250 |
| e1+e4 | 16 | 4 | 4 | 37384 | 1.000 |
| e1+e4+e5 | 14 | 5 | 2 | 4096 | 1.400 |
| e1+e4+e5 | 15 | 5 | 2 | 9544 | 1.500 |
| e1+e4+e5 | 16 | 5 | 2 | 21000 | 1.600 |

`e1+e2+e3` meets `floor(N/4)` at every `N` from 9 through 16. `e1+e4` has
`o = 2` at `N = 14` and rises to `o = 3` at `N = 15` and `o = 4` at `N = 16`.
`e1+e4+e5` has `o = 2` at `N = 14, 15, 16`.

## What the non-symmetric search returned

No captured pair has `N/(d K) > 1.75`, and no tested cubic has `o` below
`floor(N/4)` at `N = 12, 14, 16`.

Forward oracle calls, each an exact degree-`K` feasibility test:

| campaign | oracle calls | target | feasible targets |
|---|---:|---|---:|
| scan12 | 2085 | `K = 2` on traces, Maiorana–McFarland, factored cubics, block quartics | 2, both `e1+e4` at `N = 12` (`o = 2`) |
| scan14 | 1109 | `K = 2` | 2, both `e1+e4` at `N = 14` (`o = 2`) |
| scan15 | 857 | `(N = 15, d = 4, K = 2)` | 0 |
| scan16 | 739 | `K = 2` or `K = 3` | 0 |
| attack | 9208 | embeddings, single-monomial glues, sparse cubics, dual covers | 0 above ratio 1.75 |

Trace maps `Tr(alpha x^e)` used the exponents
`7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 35, 37, 41` (cubic candidates) and
`15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57` (quartic candidates),
with `alpha` a power of `x` in a primitive polynomial basis plus the weight-1
field elements. Every cubic trace tested at the target `K` was infeasible.
Maiorana–McFarland maps `<x, y^e> + g(y)` at even `N` were infeasible at the
same targets (`pi` exponents `3, 5, 7, 9, 11, 13`).

Single-monomial glues of `e1+e4` on the first 14 variables:

* `N = 15`: all `364` degree-4 monomials that use the new variable, `K = 2`, 0 feasible.
* `N = 16`: all `819` degree-4 monomials that use a new variable, `K = 2`, 0 feasible.

Embedding `e1+e2+e3` or `e1+e4` on the first `m` coordinates into `N` variables
(`o` exact when `<= 4`; otherwise the degree-`4` system is infeasible, so `o >= 5`):

| m | N | e123 o | e14 o |
|---:|---:|---:|---:|
| 10 | 12 | 4 | 4 |
| 11 | 12 | 3 | 3 |
| 12 | 12 | 3 | 2 |
| 11 | 13 | 4 | 4 |
| 12 | 13 | 4 | 3 |
| 13 | 13 | 3 | 2 |
| 12 | 14 | >= 5 | 4 |
| 13 | 14 | 4 | 3 |
| 14 | 14 | 3 | 2 |
| 13 | 15 | >= 5 | 4 |
| 14 | 15 | 4 | 3 |
| 15 | 15 | 3 | 3 |
| 14 | 16 | >= 5 | 4 |
| 15 | 16 | 4 | 4 |
| 16 | 16 | 4 | 4 |

Padding `e1+e4` from 14 variables to 15 raises `o` from 2 to 3. The ratio
`15 / 8 = 1.875` is not achieved by that cylinder.

Dual search: block-weight quadratic polynomials `P` over `F3` with `P(0) = 1`,
then an exact `F2` cover for a polynomial `q` of degree at most 3 or 4 that is
1 on `{x != 0 : P(x) != 0}`. One-block (fully symmetric) `P` had no size cap.
Two- and three-block `P` were solved only when the forced set had size at most
the campaign cap.

| N | max deg q | P tried | P solved | covers |
|---:|---:|---:|---:|---|
| 12 | 3 | 26682 | 5253 with `\|S\| <= 2500` | 0 |
| 14 | 4 | 35168 | 1161 with `\|S\| <= 8000` | 18, every one `deg = 4`, `o = 2`, ratio `1.75` |
| 15 | 4 | 41411 | 309 with `\|S\| <= 12000` | 0 |
| 16 | 4 | 45654 | 9 (the symmetric quadratics; multi-block `\|S\|` exceeded 12000) | 0 |

The 18 solutions at `N = 14` reproduce the known separator of `e1+e4`.
At `N = 15` the symmetric quadratic `1 + 2 sigma_1 + sigma_2` has 10921
nonzero points and is inside the cap; it has no degree-4 Boolean cover.

## Conclusion

The best verified ratio in this run is `14 / 8 = 1.75`, from `e1+e4` at
`N = 14`, `d = 4`, `o = 2`. The next explicit ratio is `16 / 10 = 1.60`,
from `e1+e4+e5` at `N = 16`, `d = 5`, `o = 2`. The cubic floor
`o(e1+e2+e3) = floor(N/4)` stands on `N = 9..16`, with `o = 3` at
`N = 12` and `N = 14` and `o = 4` at `N = 16`.

## Replay

```sh
g++ -O3 -std=c++17 -mavx2 scripts/wave15d_f3_oracle.cpp -o /tmp/wave15d_oracle
/tmp/wave15d_oracle selftest
/tmp/wave15d_oracle baselines --seconds 140 --out-prefix /tmp/wave15d_base
python3 -B scripts/verify_wave15d.py experiments/wave15d/witnesses.json
```

`selftest` checks `e1+e4` at `N = 14` (`K = 2` feasible, degree 2) and
`e1+e2+e3` at `N = 12` (`K = 2` infeasible, `K = 3` feasible).
The verifier prints `VERIFIED 15/15` and `TAMPER_REJECTED 75/75`.
