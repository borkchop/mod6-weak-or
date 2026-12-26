# Wave 16B: P-first ternary quadratics and cubics

## Convention

The Boolean-cube weak-OR convention used by the coefficient-correlation
checker on `main` is the one verified here:

- `q : {0,1}^N → F_2` with `q(0) = 0`
- `P : {0,1}^N → F_3` with `P(0) = 1`
- for every `x ≠ 0`, if `P(x) ≠ 0 (mod 3)` then `q(x) = 1 (mod 2)`

`d = deg_{F_2}(q)` and `K = deg_{F_3}(P)` are the multilinear degrees of
the stored tables, recomputed by Möbius inversion. The figure of merit is
`N / (d K)`.

`N_sym(d, K)` is the classical symmetric product count

```
N_sym(d, K) = max { 2^a · 3^b − 1 : 2^a − 1 ≤ d and 3^b − 1 ≤ K }.
```

## What was completed

The search was stopped at the watchdog cap. The C++ scanner
`scripts/wave16b_search.cpp` compiles, and it was not executed. No
`N = 15..20` P-first census was run. The numbers below are only the
instances that were solved before the stop and then rechecked by
`scripts/verify_wave16b.py`.

Verifier output:

```
VERIFIED 34/34
TAMPER_REJECTED 136/136
```

Each witness is checked on all `2^N` inputs. Witnesses marked
`minimum: true` are also checked to have the exact least `d`.

## Identity used for the kernels

On `{0,1}^N`, `L(x) = Σ c_i x_i mod 3` and `1 − L(x)^2 mod 3` equals `1`
when `L(x) = 0` and `0` when `L(x) ∈ {1, 2}`. This was checked on the
stored tables. With every `c_i ∈ {1, 2}`, the support size is about
`2^N / 3`, not a tiny fraction of the cube.

## Exact minimum degrees for `P = 1 − (Σ x_i)^2`

`K = 2` on every row. `d` is the exact minimum.

| N | d | K | \|supp(P) \ {0}\| | N/(dK) | N > N_sym(d,K) |
|---:|---:|---:|---:|---:|---|
| 6 | 2 | 2 | 21 | 1.500 | 6 > 5 |
| 7 | 2 | 2 | 42 | 1.750 | 7 > 5 |
| 8 | 2 | 2 | 84 | 2.000 | 8 > 5 |
| 9 | 3 | 2 | 169 | 1.500 | 9 > 11 is false |
| 10 | 3 | 2 | 340 | 1.667 | 10 > 11 is false |
| 11 | 3 | 2 | 682 | 1.833 | 11 > 11 is false |
| 12 | 4 | 2 | 1365 | 1.500 | 12 > 11 |
| 13 | 4 | 2 | 2730 | 1.625 | 13 > 11 |
| 14 | 4 | 2 | 5460 | 1.750 | 14 > 11 |

Inside the requested range `N = 12..14`, the best ratio on this family is
`14 / (4 · 2) = 1.750`. That ties `1.75` and does not exceed it. The
`N = 14` witness does satisfy `N > N_sym(4, 2) = 11`.

`N = 8` and `N = 11` exceed `1.75` on this family, and both lie outside
`N = 12..20`. The `N = 11` row also fails `N > N_sym(3, 2)`.

## Other structured P at N = 12

All rows below have exact minimum `d`.

| family | d | K | \|S\| | N/(dK) |
|---|---:|---:|---:|---:|
| `1 − L^2`, six coefficients `2` | 6 | 2 | 1365 | 1.000 |
| `1 − L^2`, seven coefficients `2` | 5 | 2 | 1364 | 1.200 |
| `1 − L^2`, eleven coefficients `2` | 4 | 2 | 1364 | 1.500 |
| `1 − L^2`, Legendre coefficients | 6 | 2 | 1365 | 1.000 |
| `(1 − L_1^2)(1 − L_2^2)`, all-ones and balanced | 4 | 4 | 483 | 0.750 |
| two balanced kernels | 6 | 4 | 483 | 0.500 |
| `(1 − L_1)(1 − L_2)`, all-ones and balanced | 6 | 2 | 1827 | 1.000 |
| three factors `(1 − L_j)` | 4 | 3 | 854 | 1.000 |
| `(1 − e_1^2)(1 − L)` | 4 | 3 | 924 | 1.000 |
| symmetric `1 + e_1` | 6 | 1 | 2730 | 2.000 |
| symmetric `1 + 2 e_1` | 8 | 1 | 2730 | 1.500 |
| symmetric `1 + 2 e_1 + e_2` | 4 | 2 | 1365 | 1.500 |
| symmetric `1 + e_2 + 2 e_3` | 3 | 3 | 2884 | 1.333 |
| symmetric `1 + 2 e_2` | 6 | 2 | 2730 | 1.000 |
| symmetric `1 + e_1 + e_2 + e_3` | 4 | 3 | 2181 | 1.000 |
| symmetric `1 + 2 e_1 + 2 e_2 + 2 e_3 + e_4` | 3 | 4 | 2014 | 1.000 |
| symmetric `1 + e_1 + 2 e_3 + 2 e_4` | 3 | 4 | 2014 | 1.000 |

Among these `N = 12` rows with `K ∈ {2, 3, 4}`, the best ratio is `1.500`.
The symmetric degree-1 polynomial `1 + e_1` has `K = 1` and ratio `2.000`.
That degree is outside the requested band `K = 2, 3, 4`.

## Classical BBR reference pairs

These are explicit symmetric pairs, not minimum-degree claims. `q` is `1`
exactly on weights not divisible by `2^a`, and `P = 1 − F^2` where `F` is
`1` exactly on weights not divisible by `3^b`.

| N | a | b | d | K | N/(dK) |
|---:|---:|---:|---:|---:|---:|
| 12 | 1 | 2 | 1 | 8 | 1.500 |
| 13 | 1 | 2 | 1 | 8 | 1.625 |
| 14 | 1 | 2 | 1 | 8 | 1.750 |
| 15 | 1 | 2 | 1 | 8 | 1.875 |
| 16 | 1 | 2 | 1 | 8 | 2.000 |
| 12 | 3 | 1 | 7 | 2 | 0.857 |
| 14 | 3 | 1 | 7 | 2 | 1.000 |
| 16 | 3 | 1 | 7 | 2 | 1.143 |

The `a = 1, b = 2` pairs at `N = 15` and `N = 16` exceed `1.75`, with
`K = 8`. For `d = 1` and `K = 8`, `N_sym(1, 8) = 2 · 9 − 1 = 17`, so
neither `N = 15` nor `N = 16` exceeds `N_sym`.

The same support as `1 − (Σ x_i)^2` at `N = 12` admits `d = 4`. The BBR
binary half of degree `7` is therefore not the minimum `d` for that `P`.

## Verdict

No verified witness with `K ∈ {2, 3, 4}` and `N ∈ {12, 13, 14}` has
`N / (d K) > 1.75`. The best such completed row is
`P = 1 − (Σ_{i=1}^{14} x_i)^2`, with exact minimum `d = 4`, `K = 2`,
ratio `1.750`, and `14 > N_sym(4, 2) = 11`.

`N = 15..20` was not searched. No bound improvement is claimed for that
range.

## Replay

```sh
python3 -B scripts/wave16b_emit_known.py
python3 -B scripts/verify_wave16b.py experiments/wave16b/witnesses.json
```
