# Wave 7C — direct `F_3` ideal, minimal dual degree, and `H`-duality

**NO DIRECT LEVER**

The exact identity `o(Z(q)) + d_H(q) = N` held on every locked row, and the
product of the stored separator and gate is the origin indicator. That
identity is a sharp reformulation, and it does not supply an independent
lower bound: the minimum gate degree is exactly `N - o`. The raw indicator
`1_{Z(q)}` usually has `F_3`-degree `N`, so the degree-sum bound from
`1_{Z(q)}` is trivial. A degree-`K` or degree-`K+1` restricted dual does not
always certify `o > K`. The vanishing degree `K_van` is not a uniform lower
bound for `o`.

No Lean file was added. No pull request.

## What was computed

`Z(q) = {x : q(x) = 0}` and `Z'(q) = Z(q) \ {0}`. All degrees are
multilinear degrees over `F_3`.

* `o` is the least degree of a separator `f` with `f(0) = 1` and
  `f|_{Z'(q)} = 0`.
* `d_H` is the least degree of a gate `H` with `H(0) = 1` and `H = 0`
  wherever `q = 1`.
* `d_R` is the least degree of a polynomial `R` such that
  `μ = R · 1_{Z'(q)}` has nonzero mass on `Z'(q)` and vanishing moments of
  every degree from `1` through `K = o - 1`.
* `K_van` is the least degree of a nonzero polynomial vanishing on all of
  `Z(q)`. `K_dep` is the least degree at which the monomial evaluations on
  `Z'(q)` become dependent.
* `deg_1Z` is the `F_3` degree of the indicator of `Z(q)`, by Möbius
  inversion.

The Gram matrix was not formed. Each locked row stores `f`, `H`, `R`, and
the two vanishing witnesses under `artifacts/certs/`.

The wrap-up cap stopped the scan before `elliptic` at `N = 12`, the dual and
staircase certificates for `e_2` at `N = 16`, the full `e_1+e_2+e_3` row at
`N = 20`, and the `d = 2..5` staircase slice. Those rows are absent from the
locked table. A separator scan did find a degree-`5` separator for
`e_1+e_2+e_3` at `N = 20`, and an origin/gate scan found `o = 10`,
`d_H = 6` for `e_2` at `N = 16`. Those two partial measurements are not
locked certificates.

## Locked table

| instance | N | o | d_H | o+d_H | deg 1_Z | K_van | K_dep | K=o-1 | d_R | d_R-K |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| linear `x_0` | 4 | 3 | 1 | 4 | 1 | 1 | 1 | 2 | 2 | 0 |
| e123 | 8 | 2 | 6 | 8 | 6 | 2 | 2 | 1 | 0 | -1 |
| Dickson | 8 | 4 | 4 | 8 | 8 | 4 | 4 | 3 | 2 | -1 |
| elliptic | 8 | 4 | 4 | 8 | 8 | 4 | 4 | 3 | 3 | 0 |
| e2 | 8 | 2 | 6 | 8 | 8 | 3 | 2 | 1 | 3 | 2 |
| mod-3 gate | 9 | 7 | 2 | 9 | 2 | 1 | 1 | 6 | 6 | 0 |
| e123 | 12 | 3 | 9 | 12 | 12 | 3 | 3 | 2 | 3 | 1 |
| Dickson | 12 | 6 | 6 | 12 | 12 | 6 | 6 | 5 | 4 | -1 |
| e2 | 12 | 6 | 6 | 12 | 12 | 6 | 6 | 5 | 3 | -2 |
| mod-3 gate | 12 | 10 | 2 | 12 | 2 | 1 | 1 | 9 | 9 | 0 |
| e123 | 14 | 3 | 11 | 14 | 14 | 4 | 3 | 2 | 1 | -1 |
| bent+cubic | 14 | 7 | 7 | 14 | 14 | 7 | 7 | 6 | 6 | 0 |
| low-cube cubic | 14 | 7 | 7 | 14 | 14 | 7 | 7 | 6 | 6 | 0 |
| random cubic | 14 | 7 | 7 | 14 | 14 | 7 | 7 | 6 | 6 | 0 |
| Dickson | 14 | 7 | 7 | 14 | 14 | 7 | 7 | 6 | 4 | -2 |
| e2 | 14 | 8 | 6 | 14 | 14 | 6 | 6 | 7 | 7 | 0 |
| e123 | 16 | 4 | 12 | 16 | 14 | 4 | 4 | 3 | 3 | 0 |
| bent+cubic | 16 | 8 | 8 | 16 | 16 | 8 | 8 | 7 | 6 | -1 |

On every locked row the stored separator and gate multiply to `δ_0`, and
`o + d_H = N`. The dual `R` has nonzero punctured mass and vanishing moments
through degree `o-1`.

## Dual degree

A degree-`≤ K` polynomial `R` is exactly the unweighted origin-pivot dual.
That dual exists on 16 of the 18 locked rows. It fails on two rows:

| instance | K | d_R | excess |
|---|---:|---:|---:|
| e2 N=8 | 1 | 3 | 2 |
| e123 N=12 | 2 | 3 | 1 |

Degree `K+1` therefore does not always suffice: `e_2` at `N = 8` needs
`K+2`. Several other rows, including Dickson at `N = 14` and bent+cubic at
`N = 16`, have `d_R < K`. The zero-padded dual `μ` has `F_3`-degree `N` on
every locked row except the random cubic at `N = 14`, where the padded
degree is `13`. Low degree of `R` does not survive multiplication by the
punctured zero indicator.

## Staircase

`K_van ≥ o` holds on 14 of the 18 locked rows, and `K_van = o` on 12 of
them. The rows with `K_van < o` are:

* `e_2` at `N = 14` has `o = 8` and `K_van = K_dep = 6`, a gap of `2`.
* The linear zero set has `o = 3` and `K_van = 1`.
* The mod-3 gates have `K_van = 1` and origin degrees `7` and `10`.

Two further rows have `K_van > o`: `e_2` at `N = 8` has `K_van = 3` and
`o = 2`, and `e_1+e_2+e_3` at `N = 14` has `K_van = 4` and `o = 3`.

The first dependence on `Z'(q)` is therefore sometimes a trapped vanishing
polynomial rather than a separator. The ideal corner does not track `o`.

## Indicator degree and the `H` bound

`deg_{F_3}(1_{Z(q)}) = N` on 12 locked rows, including Dickson, elliptic,
`e_2`, the cubics at `N = 14`, and bent+cubic at `N = 16`. The exceptions
are the linear zero set, both mod-3 gates, `e_1+e_2+e_3` at `N = 8`
(`deg = 6`) and at `N = 16` (`deg = 14`). Even on those exceptions the
bound `o ≥ N - deg(1_Z)` is weaker than the true origin degree.

Replacing the indicator by the minimum gate `H` repairs the bound and makes
it tight: `f · H = δ_0`, so `o + deg(H) ≥ N`, and the locked rows give
equality. Exhibiting any gate of degree `D` proves `o ≥ N - D`. The minimum
such `D` is `N - o`, so this certificate recovers the origin degree and
does not by itself push `o` to `ω(log N)`.

## Verdict for Muse

The sharpest route that survived the scan is the gate certificate: a single
`F_3` polynomial `H` of degree `D`, equal to `1` at the origin and `0` on
`{q = 1}`, proves `o(Z(q)) ≥ N - D`. On every locked row the best such `D`
equals `N - o`. No locked family produced a gate whose degree stays
`N - ω(log N)` by a rule independent of the separator computation. The
restricted dual degree is sometimes `K`, sometimes `K+1`, and at least once
`K+2`, so a `K+1` dual is not a uniform replacement for the failed
unweighted Gram. The vanishing ideal corner `K_van` falls below `o` on
structured rows, including `e_2` at `N = 14`.

## Replay

```sh
python3 -B experiments/wave7c_direct_f3_ideal/verify.py
```

The verifier rebuilds every locked truth table, checks each stored
separator, gate, dual, and vanishing witness, confirms `f · H = δ_0` and
`o + d_H = N`, and rejects a tampered dual.

Expected tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 18/18
```
