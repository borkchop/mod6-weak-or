# Wave 5B — Door B iterated `S_a` / multi-face duals and dichotomy stress-test

**COUNTEREXAMPLE / REFINEMENT NEEDED**

Multi-face unions and the best one-step slice `S_a = {q = 0, D_a q = 0}` match
exact origin degree on every scaling row that finished, and the certified gap
over coordinate cubes reaches `+3` after `GL(10, F_2)` twists of elliptic rank
`5` and `+5` on a low-cube cubic at `N = 14`. Iterating the slice,
`S_{a_1,...,a_t}`, shrinks the support and can only weaken the origin-degree
lower bound: the best `t`-fold slice never beat the best one-step slice, while
the worst sampled pair dropped as far as `o = 2` on elliptic rank `4`. The
candidate dichotomy therefore needs a refinement before it can fire above the
BBR thresholds. No tested polynomial evaded both multi-face duals and an
antipodal / square-form obstruction, and no dual or dichotomy claim crossed
the BBR gates `d = 2, N = 10` (`q = e_2`, SAT) or `d = 3, N = 23`
(`q = e_1+e_2+e_3`, symmetric separator degree `5 ≤ 6`, `d_3^{sq} ≤ 3`).

No Lean file was added. No pull request.

## Scaling table

`cube_dim` is the largest coordinate cube through the origin inside `Z(q)`.
`single_Sa_o` is `max_a o(S_a)`. `iterated_Sa_o` is the best origin degree
among the sampled two- and three-fold slices. `exact_o` is the `F_3` origin
degree of `Z(q)`. `gap_over_cube = exact_o - cube_dim`. Multi-face origin
degree is the origin degree of a union of strong slices, or the elliptic
two-face cutoff when that construction applies.

| family | N | cube_dim | single_Sa_o | iterated_Sa_o | multi_face_o | exact_o | gap_over_cube |
|---|---:|---:|---:|---:|---:|---:|---:|
| elliptic r=4 | 8 | 3 | 4 | 4 | 4 | 4 | 1 |
| elliptic r=5 | 10 | 4 | 5 | 5 | 5 | 5 | 1 |
| elliptic r=6 | 12 | 5 | 6 | 6 | 6 | 6 | 1 |
| elliptic r=4 GL seed 0 | 8 | 2 | 4 | 4 | 4 | 4 | 2 |
| elliptic r=4 GL seed 1 | 8 | 2 | 4 | 4 | 4 | 4 | 2 |
| elliptic r=4 GL seed 2 | 8 | 2 | 4 | 4 | 4 | 4 | 2 |
| elliptic r=4 GL seed 3 | 8 | 2 | 4 | 4 | 4 | 4 | 2 |
| elliptic r=5 GL seed 0 | 10 | 2 | 5 | 5 | 5 | 5 | 3 |
| elliptic r=5 GL seed 1 | 10 | 2 | 5 | 5 | 5 | 5 | 3 |
| Dickson r=4 | 8 | 4 | 4 | 4 | 4 | 4 | 0 |
| Dickson r=4 GL seed 0 | 8 | 3 | 4 | 4 | 4 | 4 | 1 |
| Dickson r=4 GL seed 1 | 8 | 2 | 4 | 4 | 4 | 4 | 2 |
| Dickson r=4 GL seed 2 | 8 | 4 | 4 | 4 | 4 | 4 | 0 |
| random cubic N=8 seed 1 | 8 | 4 | 4 | 4 | 4 | 4 | 0 |
| random cubic N=8 seed 2 | 8 | 3 | 4 | 4 | 4 | 4 | 1 |
| random cubic N=10 seed 1 | 10 | 4 | 5 | 5 | 5 | 5 | 1 |
| random cubic N=10 seed 2 | 10 | 3 | 5 | 5 | 5 | 5 | 2 |
| random cubic N=12 seed 1 | 12 | 4 | 5 | 5 | 6 | 6 | 2 |
| random cubic N=14 seed 1 | 14 | 4 | 6 | 6 | 7 | 7 | 3 |
| GL-twisted cubic N=10 | 10 | 3 | 4 | 4 | 5 | 5 | 2 |
| GL-twisted cubic N=12 | 12 | 2 | 5 | 5 | 6 | 6 | 4 |
| low-cube cubic N=10 | 10 | 2 | 4 | 4 | 5 | 5 | 3 |
| low-cube cubic N=12 | 12 | 2 | 5 | 5 | 6 | 6 | 4 |
| low-cube cubic N=14 | 14 | 2 | 6 | 6 | 7 | 7 | 5 |
| `e1+e2+e3` | 12 | 0 | 3 | 3 | 3 | 3 | 3 |
| `e1+e2+e3` | 14 | 0 | 3 | 3 | 3 | 3 | 3 |
| `e1+e2+e3` | 16 | 0 | 4 | 4 | 4 | 4 | 4 |
| `e1+e2+e3` | 18 | 0 | 4 | 4 | 4 | 4 | 4 |

Untwisted elliptic rank `r` keeps the Strike 8 gap `o - cube = +1`. Twists
open that gap to `+2` at rank `4` and `+3` at rank `5`, and the one-step
slice still recovers exact `o`. On random and low-cube cubics at `N = 12, 14`
the one-step slice stalls one below exact `o`, and the union of strong slices
closes the gap. That is the only place multi-face gluing beat one-step `S_a`.

Iterated slices stall in the other direction. Sampled pair minima were `2`
on elliptic rank `4`, `3` on elliptic rank `5`, and `4` on elliptic rank `6`.
A legal iterated slice remains inside `Z(q)` and contains the origin, so
`o(S_{a_1,...,a_t}) ≤ o(Z(q))`, but the set is smaller and the lower bound
is weaker.

The coordinate two-face dual of elliptic rank `r` certifies `o ≥ r` in the
original basis. Pushing that measure through `GL(N, F_2)` keeps the support
inside the twisted zero set, and the pushed origin weight stays nonzero, but
coordinate moments are not `GL`-invariant. The extracted dual on the twisted
truth table is the certificate that `o` survived the twist.

## Dichotomy hunt

The hunt asked for degree-`2` polynomials at `N = 8, 10` and degree-`3`
polynomials at `N = 10, 12, 14, 16` with small origin degree and no
coordinate-block or literal-face restriction to a parity-like derivative.

No instance evaded both multi-face duals and the antipodal / square-form
test. Dickson rank `4` is the cube-tight quadratic: multi-face origin degree
equals `cube_dim = 4`, and degree-`2` square form is UNSAT, so
`d_3^{sq} ≥ 3 > 2`.

Small-origin survivors sit at or below the BBR thresholds:

| q | d | N | o | d_3^{sq} | antipodal restriction | note |
|---|---:|---:|---:|---|---|---|
| `e_2` | 2 | 8 | 2 | `≤ 1` | none found | below BBR |
| `e_2` | 2 | 10 | 4 | `≤ 2` | none found | BBR gate, SAT |
| `e_2` | 2 | 11 | 5 | `≥ 3` because `o = 5` | none found | first `e_2` row with `o > 2d` |
| random quadratic seed 0 | 2 | 8 | 4 | `≤ 2` | none found | below BBR |
| `e1+e2+e3` | 3 | 10 | 2 | `≤ 1` | none found | below BBR |
| `e1+e2+e3` | 3 | 12, 14 | 3 | unknown here | none found | `o ≤ 6` |
| `e1+e2+e3` | 3 | 16 | 4 | `≥ 3` by pair-block pullback to `parity_8` | yes | `3` does not exceed `d = 3` |
| random / low-cube cubics | 3 | 10, 12 | 5 or 6 | unknown or `≥ 3` | none found | `o ≤ 6` |

The exact threshold on this scan:

* Degree `2`. The BBR member `e_2` at `N = 10` has `o = 4 = 2d` and a
  verified degree-`2` square partner. At `N = 11`, `e_2` has `o = 5 > 4`,
  so origin degree already rules out a degree-`2` partner. Random
  quadratics at `N = 10` already have `o = 5` and, where the degree-`2`
  DFS finished, `d_3^{sq} ≥ 3`.
* Degree `3`. Through `N = 16`, `e1+e2+e3` still has `o ≤ 4 ≤ 6`. The
  pair-block restriction to `parity_8` appears at `N = 16` and forces
  `d_3^{sq} ≥ 3`, which matches the degree budget and does not kill a
  degree-`3` partner. The BBR member at `N = 23` still has a symmetric
  separator of degree `5` and a symmetric square partner of degree `3`.
  The dichotomy can fire for degree `3` only above that gate, and the
  `parity_8` obstruction is not strong enough by itself.

`e1+e2+e3` at `N = 16` is the clearest refinement: Door A gives only
`o = 4`, Door B as written asks for `d_3^{sq} > 3`, and the antipodal
block restriction supplies `d_3^{sq} ≥ 3`. Neither clause of the candidate
theorem forces `d_3^{sq} > d` there. That is consistent with BBR, because
`N = 16 < 23`.

## BBR sanity gates

| instance | result |
|---|---|
| `d = 2`, `N = 10`, `q = e_2` | `o = 4`, one-step slice `o = 3`, degree-`2` square partner SAT |
| `d = 2`, `N = 11`, `q = e1+e2+e3` | `o = 2`, linear square partner SAT |
| `d = 3`, `N = 16`, `q = e1+e2+e3` | `o = 4 ≤ 6` |
| `d = 3`, `N = 23`, `q = e1+e2+e3` | symmetric separator degree `5 ≤ 6`; symmetric degree-`2` square partner absent; symmetric degree-`3` square partner present |

No slice or multi-face lower bound exceeded these origin degrees.

## Independent verifier

`verify.py` rebuilds every stored dual moment from the support, checks
`supp(μ) ⊂ Z(q)`, `μ(0) ≠ 0`, and orthogonality to every monomial of degree
`≤ o-1` over `F_3`. It recomputes separator degree by the `F_3` Möbius
transform, reconstructs the elliptic two-face duals from the formula, checks
that `S_a ⊂ Z(q)` while `Z(D_a q)` leaves `Z(q)`, and recomputes the
`e1+e2+e3` pair-block pullback at `N = 16`. Tampered dual weights, dropped
origins, zeroed separators, a flipped pullback, and a zeroed square-form
value were all rejected.

```
VERIFIED 28/28 constructed 3/3 hunt 32/32 tamper_events 56
TAMPER_REJECTED
BBR_SANITY_OK
```

## Replay

Each script is capped at 180 seconds.

```sh
python3 -B experiments/wave5b_door_b_dichotomy/run_scaling.py
python3 -B experiments/wave5b_door_b_dichotomy/run_n18.py
python3 -B experiments/wave5b_door_b_dichotomy/run_hunt.py
python3 -B experiments/wave5b_door_b_dichotomy/run_bbr.py
python3 -B experiments/wave5b_door_b_dichotomy/verify.py
```

## What this does not prove

* Multi-face origin degree matching exact `o` through `N = 18` is a finite
  certificate, and `e1+e2+e3` still has `o = 4` at `N = 18`.
* Iterated `S_a` did not produce a lower bound above the best one-step slice.
* Degree-`3` square form at `N = 12, 14, 16` was not decided except for the
  `N = 16` lower bound `d_3^{sq} ≥ 3` coming from `parity_8`.
* No asymptotic lower bound past `Ω(log N)` was extracted.
