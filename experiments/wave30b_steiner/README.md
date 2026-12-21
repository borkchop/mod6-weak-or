# Overlapping design incidence search at `d = 3`, `N = 28` and `d = 4`, `N = 37`

Status: computational search, outside Lean. **No weak-OR pair past the standing ceilings was found.**

Standing seeds, rechecked on the full Boolean cube:

* degree `3` at `N = 27`: `q = e1+e2+e3` over `F_2`, `F = 2 e2 + e3` over `F_3`;
* degree `4` at `N = 36`: `q = e1+e2+e3+e4` over `F_2`, `F = e2+e3+e4` over `F_3`.

The same symmetric formulae fail at `N = 28` and `N = 37`.

## Attack

Disjoint block partitions leave the two sides independent across blocks. This search instead builds both polynomials from overlapping combinatorial designs:

* Steiner triple system `STS(27)` from `AG(3,3)`, plus an apex point;
* a second `STS(27)` on a permuted labelling, unioned with the first;
* lines of `PG(3,2)` on 15 points, with the remaining points attached by overlapping triples;
* 3-subsets and 4-subsets of lines of `PG(2,5)` and `AG(2,5)`;
* Paley triangles and 4-cliques on `Z/29Z`, `Z/31Z` and `Z/37Z`;
* punctured `SQS(32)` from affine planes of `AG(5,2)`;
* circulant triple and quadruple systems;
* a one-point overlapping extension of each standing seed.

Coefficients on those blocks, together with lower-degree terms, were varied by simulated annealing and WalkSAT-style flips. For a fixed ternary polynomial the engine also ran `F_2` CEGAR on sampled zeros, using every monomial of degree at most `3` at `N = 28` and every monomial of degree at most `3` plus the active design blocks at `N = 37`.

A candidate was accepted only after a full-cube scan. No candidate reached that gate.

## Results

| target | trials | CEGAR sample-unsat | CEGAR sample-sat | best sampled common zeros | full-cube capture |
|---|---:|---:|---:|---:|---|
| `d = 3`, `N = 28` | 208 | 72 | 0 | 289 | none |
| `d = 4`, `N = 37` | 54 | 0 | 29 | 202 | none |

At `d = 3`, `N = 28`, every CEGAR instance that finished on its sample was unsatisfiable: the sampled zeros of `F` already forced a contradictory `F_2` system for every cubic `q`. At `d = 4`, `N = 37`, some samples admitted a low-degree `q`, but every such pair still had common zeros on a larger random sample. The best sampled counts stayed in the hundreds.

## Replay

```
make
timeout 180 ./engine selftest
timeout 180 ./verify
timeout 180 ./engine search 150
```

`verify` prints `BBR_SANITY_OK`, `TAMPER_REJECTED` and `CAPTURES 0`. It recomputes degrees, checks vanishing at the origin, and scans the full cube. The tamper test drops one linear coefficient from the `N = 27` seed and demands rejection.

`engine selftest` checks Gray-code evaluation against direct evaluation, the standing `N = 27` seed, the failure of that seed at `N = 28`, and CEGAR recovery of a cubic partner on sampled zeros of the `N = 27` ternary seed.

## Verdict

`NO_CAPTURE`
