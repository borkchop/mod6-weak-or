# Group-invariant `d = 3` hunt at `N = 28`

**Result.** No `N = 28` witness was found. Twenty of the tested groups are
UNSAT for a fully `G`-invariant pair `(q, b)` of degree at most 3. Five
larger-orbit groups timed out in this environment. The `N = 27` record
therefore still stands.

A claimed witness is accepted only after `verify.c` reports
`violations=0` on every nonzero point. No such `N = 28` file was written.

## Validation gate

The orbit CEGAR and both checkers were calibrated on the known symmetric
pair `q = e_1+e_2+e_3`, `b = 2e_2+e_3` (or its global sign flip).

| instance | `M` | result | independent scan |
|---|---:|---|---|
| `S_27` at `N = 27` | 3 | SAT, symmetric witness | `verify`: 0 / 134217727 |
| `AGL(1,27)` at `N = 27` | 7 | SAT, same symmetric pair | `verify`: 0 / 134217727 |
| `AGL(1,27)` index 2 at `N = 27` | 11 | SAT, same symmetric pair | `verify`: 0 / 134217727 |
| `S_26` at `N = 26` | 3 | SAT, symmetric restriction | `verify`: 0 / 67108863 |
| `AGL(1,27)` at `N = 27`, non-symmetric required | 7 | UNSAT | — |
| `AGL(1,27)` index 2 at `N = 27`, non-symmetric required | 11 | UNSAT | — |

The fast checker also reproduced the known `N = 28` failure of the
symmetric pair: exactly one violation, at the full set.

This run did **not** produce an independently verified non-symmetric
witness at `N = 26` or `N = 27`. Single-orbit and cyclic-distance
perturbations of the symmetric pair all left millions of violations.
The two AGL searches show that every AGL-invariant pair on 27 points is
fully symmetric.

Checker timings on this machine: `check_fast` about 0.7 s at `N = 28`;
`verify` about 4–7 s.

## Orbit census

`M = m_1 + m_2 + m_3` is the number of degree-`≤ 3` monomial orbits.
`A_7` and `S_7` on 7 points plus 21 pairs induce the **same** degree-`≤ 3`
orbit partition, so one UNSAT run covers both.

| group | `|G|` | point orbits | `m_1,m_2,m_3` | `M` |
|---|---:|---|---|---:|
| `S_7 ≀ S_4` on 4 blocks of 7 | large | 28 | 1,2,3 | 6 |
| `S_4 ≀ S_7` on 7 blocks of 4 | large | 28 | 1,2,3 | 6 |
| `S_27` plus a fixed apex | large | 27+1 | 2,2,2 | 6 |
| `AGL(1,7) ≀ S_4` | large | 28 | 1,2,4 | 7 |
| `F_3^3 ⋊ SL(3,3)` plus apex | 151632 | 27+1 | 2,2,3 | 7 |
| `S_8` on unordered pairs | 40320 | 28 | 1,2,5 | 8 |
| `AGL(1,27)` plus apex | 702 | 27+1 | 2,2,6 | 10 |
| `AGL(1,7) ≀ C_4` | large | 28 | 1,3,6 | 10 |
| `S_4 × S_7` diagonal on 4×7 | 120960 | 28 | 1,3,6 | 10 |
| `S_7 × S_4` diagonal on 7×4 | 120960 | 28 | 1,3,6 | 10 |
| `AGL(1,27)` index 2 plus apex | 351 | 27+1 | 2,2,10 | 14 |
| `S_4 × AGL(1,7)` | 1008 | 28 | 1,3,10 | 14 |
| `PSL(2,8)` on conjugate pairs | 504 | 28 | 1,3,14 | 18 |
| `S_7` / `A_7` on points plus pairs | 5040 / 2520 | 7+21 | 2,5,14 | 21 |
| `PGL(2,7)` on pairs of `P^1(F_7)` | 336 | 28 | 1,4,19 | 24 |
| `C_4 × AGL(1,7)` | 168 | 28 | 1,5,23 | 29 |
| `S_4 × D_7` | 336 | 28 | 1,7,24 | 32 |
| `PSL(2,7)` on pairs of `P^1(F_7)` | 168 | 28 | 1,5,29 | 35 |
| `S_4 × C_7` | 168 | 28 | 1,7,38 | 46 |
| `GL(3,2)` on Fano points plus pairs | 168 | 7+21 | 2,8,41 | 51 |
| `C_4 × D_7` | 56 | 28 | 1,11,65 | 77 |
| `D_14 × C_2` | 56 | 28 | 1,15,65 | 81 |
| `C_4 × C_7` | 28 | 28 | 1,14,117 | 132 |
| `F_3^3` translations plus apex | 27 | 27+1 | 2,14,130 | 146 |

Full machine-readable counts are in `artifacts/orbit_census.json`.

## `N = 28` CEGAR table

Times include orbit enumeration, seed construction, SAT, and any checker
calls. UNSAT certificates are the blocking-profile lists in `proofs/`.

| group | `M` | status | CEGAR iters | profiles | wall seconds |
|---|---:|---|---:|---:|---:|
| `S_27` plus fixed apex | 6 | UNSAT | 10 | 34 | 28.1 |
| `S_7 ≀ S_4` | 6 | UNSAT | 1 | 37 | 34.3 |
| `S_4 ≀ S_7` | 6 | UNSAT | 1 | 40 | 35.1 |
| `AGL(1,7) ≀ S_4` | 7 | UNSAT | 1 | 55 | 32.4 |
| `F_3^3 ⋊ SL(3,3)` plus apex | 7 | UNSAT | 6 | 73 | 93.5 |
| `S_8` on pairs | 8 | UNSAT | 1 | 178 | 54.9 |
| `AGL(1,27)` plus apex | 10 | UNSAT | 8 | 872 | 34.6 |
| `AGL(1,7) ≀ C_4` | 10 | UNSAT | 1 | 85 | 22.0 |
| `S_4 × S_7` | 10 | UNSAT | 1 | 139 | 30.8 |
| `S_7 × S_4` | 10 | UNSAT | 1 | 139 | 32.1 |
| `AGL(1,27)` index 2 plus apex | 14 | UNSAT | 8 | 1111 | 34.5 |
| `S_4 × AGL(1,7)` | 14 | UNSAT | 1 | 736 | 31.8 |
| `PSL(2,8)` conjugate pairs | 18 | UNSAT | 1 | 484 | 27.5 |
| `A_7` points plus pairs | 21 | UNSAT | 7 | 376 | 24.8 |
| `S_7` points plus pairs | 21 | UNSAT | 6 | 327 | 24.3 |
| `PGL(2,7)` pairs | 24 | UNSAT | 1 | 528 | 25.6 |
| `C_4 × AGL(1,7)` | 29 | UNSAT | 1 | 978 | 27.6 |
| `S_4 × D_7` | 32 | UNSAT | 1 | 478 | 32.5 |
| `PSL(2,7)` pairs | 35 | UNSAT | 1 | 382 | 24.1 |
| `S_4 × C_7` | 46 | UNSAT | 1 | 735 | 30.4 |
| `GL(3,2)` Fano points plus pairs | 51 | TIMEOUT | 1 | 2586 | 109.4 |
| `C_4 × D_7` | 77 | TIMEOUT | 1 | 3309 | 130.8 |
| `D_14 × C_2` | 81 | TIMEOUT | 1 | 4227 | 139.4 |
| `C_4 × C_7` | 132 | TIMEOUT | 1 | 3138 | 141.4 |
| `F_3^3` translations plus apex | 146 | TIMEOUT | 1 | 2792 | 147.1 |

The new projective case `PSL(2,7)` on 28 pairs is UNSAT: the smaller group
has `M = 35`, more freedom than `PGL(2,7)`, and still admits no invariant
pair.

## Timeouts and earlier certificates

This environment's CaDiCaL 3.1.1 did not finish the five largest instances
within the per-solve cap. Those rows are **not** claimed as UNSAT by this
run.

Earlier repository certificates already exclude some of the same actions:

* `experiments/orbit28/solve.log`: `PSL(2,8)` and `PGL(2,7)` UNSAT.
* `experiments/odd28/solve.log`: `GL(3,2)` on Fano points plus pairs, and
  `C_4 × D_7`, UNSAT.
* `experiments/odd_order28`: the index-2 subgroup of `AGL(1,27)` plus apex
  is UNSAT.
* `experiments/parallel_lines28.py`: if `b` is invariant under the 27
  translations of `F_3^3`, no binary partner `q` exists, invariant or not.

`D_14 × C_2` and `C_4 × C_7` remain unresolved here.

## What this rules out

Every fully invariant degree-`≤ 3` pair is excluded for the twenty UNSAT
groups in the table, including the four families requested for this lane
that finished: projective `PSL/PGL` actions, the `1+27` affine actions
through `AGL(1,27)`, the `4 × 7` products through `S_4 × C_7`, and the
block wreath products with `M ≤ 10`.

No globally non-symmetric `N = 28` pair was obtained, so the search does
not break the `N = 27` record.
