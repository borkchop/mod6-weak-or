# Wave 52A: high-rank search for `M(d, 2) > 3d + 4`

**Verdict.** No verified witness beating `M(d, 2) ≥ 3d + 4` was found.

| target | result |
|---|---|
| `d = 2`, `s = 2`, `N = 11`, `rank(h) ≥ 4`, not `supp(F) ⊆ supp(g)` | no witness; best verified near-miss **1 escape**, rank 8 |
| `d = 3`, `s = 2`, `N = 14` | no witness; best structured local search **165 escapes** |
| `d = 4`, `s = 2`, `N = 17` | no witness; best near-miss **1 escape** on the extended squares/symmetric family (quadratic rank 0) |

The open cells `M(2,2) ≥ 11`, `M(3,2) ≥ 14`, and `M(4,2) ≥ 17` remain undecided. Full-cell SAT at `N = 11` with the rank and support constraints returned UNKNOWN after 900 s.

Code, logs, and candidates: [`experiments/wave52a_highrank/`](../experiments/wave52a_highrank/).

## Setting

A pair is a ternary quadratic `F` with `F(0) = 0` and a binary polynomial `g = 1 + h` of degree at most `d` with `h(0) = 0`. An *escape* is a nonzero `x ∈ {0,1}^N` with `F(x) = 0` and `h(x) = 0`. `M(d, 2)` is the largest `N` admitting a pair with no escapes.

The known construction gives `M(d, 2) ≥ 3d + 4`. Wave 51 left `N = 11` (`d = 2`) and `N = 14` (`d = 3`) open.

This wave searched the high-rank region isolated by the local rank-2 analysis supplied with the task: a degree-2 `h` of symplectic rank at most 2 cannot support an `N = 11`, `s = 2` pair, so any such witness must have rank at least 4 (some 4×4 principal Pfaffian of the quadratic part nonzero over `F_2`). The class `supp(F) ⊆ supp(g)` at `N = 11` was treated as already UNSAT and was not re-solved. Neither claim was formalized in Lean.

Known `N = 10` witnesses already have symplectic rank 8–10, so the rank floor is necessary but does not by itself make the `N = 11` search easier. Rank of the quadratic part is also the wrong high-rank proxy for the `d = 4` squares family, whose `h` has no quadratic monomials.

## Controls

The independent verifier `verify.py` brute-forces all `2^N − 1` nonzero points and applies a one-coefficient tamper.

* Wave 48 SAT `N = 10` pair, squares pairs for `d = 2, 3, 4`: `VERIFIED`, `TAMPER_REJECTED`.
* Engine control: `fsolve` recovered a rank-10 `N = 10` pair from the squares `F` ([witnesses/control_N10_fsolve.json](../experiments/wave52a_highrank/witnesses/control_N10_fsolve.json)).
* SAT control: fixed-`h` encoding recovered an `F` for the Wave 48 `N = 10` `h` in 2.1 s.

## Searches

### Local search

`engine.c` implements joint annealing on `(F, h)`, `h`-first search with WalkSAT on `F`, and `F`-annealing with exact `F_2` decoding of a degree-`≤ d` interpolant `h` (ISD when the interpolation system is inconsistent). Rank `≥ 4` is enforced on quadratic `h`.

| run | best escapes | rank | note |
|---|---:|---:|---|
| `fsolve` `N = 11`, squares seed | **1** | 8 | verified; escape `x = 511` |
| joint SA `N = 11` | 37 | 8 | |
| `h`-first `N = 11` | 76 | 10 | |
| joint / `h`-first `N = 14` | 659 | 12–14 | |
| joint `N = 17` | 20745 | 16 | random-start SA is far from the structured near-miss |

The `N = 11` 1-escape pair is the squares construction with the large block enlarged from 8 variables to 9:

* `F = (x_0 + ⋯ + x_8)^2 + (x_9 + x_10)^2`
* `h = e_2(x_0, …, x_8)`
* unique escape `x = 511` (the nine block bits set)

Exact Reed–Muller interpolation shows that this `F` admits no degree-2 `h` with 0 escapes. Fixed-`h` SAT shows that this `h` admits no quadratic `F` at all (UNSAT, 0.75 s). Repair that mutates both `F` and `h` stayed at 1 escape.

### Structured and random fixed-`h` SAT

For each fixed `h`, the inverted problem “does a quadratic `F` miss 0 on `Z(h) \ {0}`?” was solved by SAT. Local search on `F` was run first as a screen.

**`N = 11`, `d = 2`.** 34 structured families, all rank ≥ 6: bent matchings, circulants, `K_11`, Paley truncation, two-block couplings, extensions of the three known `N = 10` witnesses, and random high-rank graphs. All 34 were **UNSAT**. Local search reached 1 escape on `K_11` and on `K_10` plus the extra vertex; both are UNSAT, so those 1-escape counts are optimal for those `h`. A further 40 random rank-≥4 forms were all **UNSAT**.

**`N = 14`, `d = 3`.** 14 structured families: 13 UNSAT in the first pass; the remaining extension of the squares cubic (`n14_ext_squares_x13`) was UNSAT with CaDiCaL in 515 s. 12 random cubics were UNSAT. Best local-search escape count on the squares extensions: 165.

**`N = 17`, `d = 4`.** 10 structured families: 9 UNSAT quickly. The symmetric extension `e_1 + e_4` on 16 variables plus `x_16` reached 1 escape under squares-seeded `F` search (escape `x = 32767`) and was UNSAT with CaDiCaL in 427 s. Random-start `F` search on the same `h` stayed above 20 000 escapes, so the 1-escape count is a structured near-miss, not a generic one.

### Full-cell SAT

`sat_cell.py` encodes the unrestricted `N = 11`, `d = 2` cell together with `rank(h) ≥ 4` and `¬(supp(F) ⊆ supp(g))`. Glucose 4 returned UNKNOWN after 900 s (24 511 variables, 104 302 clauses).

## Structural obstacle

The searches keep returning to the same failed extension of the `3d + 4` squares family.

At the extremal size `N = 3d + 4`, `h` vanishes on the large block exactly at weights `0, 1 (mod 3)` in the range used by the construction, and the two-variable square kills the remaining pair. Enlarging the large block by one variable produces a weight divisible by 3 at which the symmetric `h` of the next size still vanishes, while the quadratic `F` also vanishes. That point is a single escape. Changing `F` or `h` inside the same support does not remove it: for the three enlarged symmetric forms tested here, fixed-`h` SAT is UNSAT.

High symplectic rank does not remove the obstruction. Complete-graph and bent-matching quadratics at `N = 11` have rank 10 and still admit no quadratic `F`. Random high-rank `h` behaves the same way.

The remaining open decision is the unrestricted cell, not a missing structured family among those tested. A witness, if it exists at `N = 11`, has rank at least 4, is not support-contained, and lies outside the squares enlargement, the `N = 10` extensions, and the random/structured forms screened here.

## Reproduce

```sh
cd experiments/wave52a_highrank
gcc -O3 -march=native -o engine engine.c -lm
python3 verify.py witnesses/control_N10_fsolve.json
./engine fsolve 10 2 2 5 4          # control: recovers an N=10 pair
python3 structured.py 1
python3 sat_fixed_h.py 11 2 data/hfam/n11_K11.txt --time 30
python3 sat_cell.py 11 2 --time 900 --rankmin 4 --notsupp
```
