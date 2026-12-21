# Wave 6B — Weighted and Fourier Gram matrices

**PARTIAL / STRUCTURED WEIGHTS**

Unweighted punctured Grams over `F_3` are often rank-deficient, and the
unweighted origin-pivot test sometimes fails even when `o(Z(q)) > K`.
A small deterministic family of character weights restores a rigorous
origin-pivot certificate on every finished row with `o > K`, including the
BBR instance `e1+e2+e3` at `N = 23` and `K = 4`. The winning character is
not uniform, zero deficiency is not uniform, and shifted Grams almost never
reach full rank. This is a finite certificate pattern, not an
`omega(log N)` theorem.

No Lean file was added. No pull request.

## What was tested

Monomial evaluation on `Z'(q) = Z(q) \ {0}`, degree `K`. The weighted Gram
entry is

```
G^{(alpha)}_{S,T} = sum_{x in Z'(q)} (-1)^{<alpha,x>} x^{S union T}  (mod 3),
```

with `(-1)` represented by `2` in `F_3`. Parity `(-1)^{|x|}` is the all-ones
character. Origin-pivot success means `G c = e_empty` is solvable, which
produces a dual `mu(x) = (-1)^{<alpha,x>} Q(x)` and proves `o > K` even when
`rank(G) < rank(E)`.

Reference cubics were rebuilt from Wave 5B. The low-cube cubic at `N = 14`
matches the stored truth table, with coordinate cube `2`, linear zero-flat
`5`, and origin degree `7`.

## Core table

`unw_d = rank(E) - rank(G')`. `pivot` is the origin-pivot certificate.
`rescue` names a weight that certifies `o > K` when the unweighted pivot fails.

| instance | N | o | K | rank(E) | unw rank | unw d | unw pivot | rescue |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| elliptic r=4 | 8 | 4 | 3 | 93 | 79 | 14 | yes | unweighted pivot, Delta>0 |
| Dickson r=4 | 8 | 4 | 3 | 93 | 73 | 20 | yes | parity rank = M |
| elliptic r=6 | 12 | 6 | 5 | 1586 | 1343 | 243 | yes | unweighted pivot, Delta>0 |
| Dickson r=6 | 12 | 6 | 1 | 13 | 6 | 7 | no | parity, rank = M |
| Dickson r=6 | 12 | 6 | 2 | 79 | 54 | 25 | no | parity, rank = M |
| GL cubic | 12 | 6 | 5 | 1586 | 1585 | 1 | yes | parity rank = M |
| random cubic | 14 | 7 | 2 | 106 | 105 | 1 | no | parity or `e_0`, rank = M |
| random cubic | 14 | 7 | 6 | 6476 | 6475 | 1 | yes | parity rank = M |
| low-cube cubic | 14 | 7 | 3 | 470 | 469 | 1 | no | `alpha=63` or alternating |
| low-cube cubic | 14 | 7 | 6 | 6476 | 6476 | 0 | yes | unweighted full rank |
| `e1+e2+e3` | 12 | 3 | 2 | 79 | 55 | 24 | no | `alpha=63`, rank = M |
| `e1+e2+e3` | 14 | 3 | 2 | 106 | 105 | 1 | yes | unweighted pivot |
| `e1+e2+e3` | 16 | 4 | 3 | 697 | 578 | 119 | yes | unweighted pivot |
| `e1+e2+e3` | 20 | 5 | 4 | 6196 | 5226 | 970 | yes | unweighted pivot |
| `e1+e2+e3` | 23 | 5 | 3 | 2048 | 2047 | 1 | no | `alpha=63`, dual stored |
| `e1+e2+e3` | 23 | 5 | 4 | — | 2255 / 10903 | — | no | `alpha=63`, dual stored |

On every finished core row, `o > K` if and only if some tested weight
passed the origin-pivot test, and `o <= K` produced no false pivot.
The low-cube `K = 6` family scan hit the batch timeout; the unweighted
Gram alone has full rank `6476` and certifies `o > 6`.

Shifted Grams `G^{(shift, e_0)}` stayed strictly below `M` on the rescued
rows, so the one-step shift did not supply the missing certificate.
The 3-slice restricted Gram certified the low-cube cubic at `K = 3` and
`K = 5`, matching the Wave 5E union, and did not inflate `e1+e2+e3`.

## Fourier bridge

For masks of weight at most `4` on elliptic rank `4` and on `e1+e2+e3`
at `N = 8`, the punctured monomial moment equals the Walsh expansion

```
sum_{x in Z'(q)} x^U = 2^{-|U|} sum_{V subset U} (-1)^{|V|} (hat{1_Z}(V) - 1).
```

The character-weighted constant moment is the punctured Walsh coefficient
`hat{1_Z}(alpha) - 1`. The integer unweighted Gram at `K = 2` has no
diagonally dominant row, so non-degeneracy is not a diagonal-dominance
phenomenon. Character weights change the Walsh frequency and can remove
an `F_3` isotropy that the unweighted sum conceals.

## Gates and verifier

`e1+e2+e3` at `N = 23` has the symmetric separator of degree `5 <= 6`.
The zero set of `b = sum x_i` in `F_3`, i.e. weights divisible by `3`, has
origin degree `4, 6, 7, 7, 7` at `N = 6, 8, 9, 10, 12`, each at least
`floor(N/3)`.

```
VERIFIED 72/72
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
```

## Candidate for Muse

**Character origin-pivot certificate.** Let `q` be a binary polynomial with
`q(0) = 0`, and let `K < o_{F_3}(Z(q))`. Suppose there is a character
`alpha` in the deterministic family `{0, 1, e_i, 63, alternating, all-ones}`
such that the weighted Gram `G^{(alpha)}` on monomials of degree `<= K`
admits a solution of `G^{(alpha)} c = e_empty`. Then
`mu(x) = (-1)^{<alpha,x>} Q_c(x)` is a dual measure on `Z'(q)` and
`o_{F_3}(Z(q)) > K`.

The scan supports the existence clause on every finished row with `o > K`,
including the BBR cubic at the sharp degree `K = 4`. It does not prove that
such an `alpha` exists for every cubic once `N` is large, and it does not
beat `Omega(log N)`. The obstruction that remains is instance dependence:
parity clears Dickson deficiency, while `e1+e2+e3` at `N = 12` and `N = 23`
needs the weight-6 character `alpha = 63`.

## Replay

```sh
python3 -B experiments/wave6b_weighted_gram/run_core.py
python3 -B experiments/wave6b_weighted_gram/run_bridge.py
python3 -B experiments/wave6b_weighted_gram/run_gates.py
python3 -B experiments/wave6b_weighted_gram/verify.py
```

Each script is capped at 180 seconds. `run_core.py` stops the low-cube
`K = 6` family scan at the batch timeout; the unweighted `K = 6` certificate
is recorded in `artifacts/supplement.json`.
