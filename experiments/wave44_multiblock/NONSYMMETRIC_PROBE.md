# Non-symmetric d = 3 probe (hand-off priority 2): negative calibration

Goal: for a fixed q over F_2 that is not block-symmetric, decide exactly whether
some F over F_3 (degree ≤ 3, zero constant term) is nonzero on all of
Z(q) \ {0} at N = 28. PR #160 already rules out all 2/3/4-block-symmetric
shapes at this N, and PR #162 rules out 20 cyclic families.

## Method

`ns_probe.py` runs a counterexample-guided loop:

- **Master.** CaDiCaL over all 3,682 ternary F coefficients, constrained only at the points collected so far.
- **Checker.** `zeta_check.c` computes q(x) and F(x) on all 2^N points with subset-sum transforms. This is exact and takes a few seconds at N = 28. It returns the lowest-weight common zeros.

Every point the checker returns is a real zero of q. So an UNSAT master proves that the given q admits no F, and a zero count gives a weak-OR pair.

Build and run:

```bash
gcc -O3 -march=native -o zeta_check zeta_check.c
ZETA_CHECK=./zeta_check python3 ns_probe.py sym 16
ZETA_CHECK=./zeta_check python3 ns_probe.py rand0.5 28 --seed 1
```

## Result

| q | N | outcome |
|---|---|---|
| e1+e2+e3 (symmetric) | 12 | SAT in 2 rounds, zero count 0 |
| e1+e2+e3 (symmetric) | 16 | No convergence in 600 s. After 16 rounds, about 5,200 common zeros remain, and each master call takes about 40 s. A symmetric F is known to exist. |
| random, density 1/2, seeds 1 and 2 | 28 | After 280 s, 39 rounds and about 3,800 points, the master is still SAT. About 44.7M common zeros remain, about 1/3 of Z(q). |

The free-F master does not scale. Low-weight zeros never force a
contradiction, because a degree-3 F can almost always be made nonzero on a
small subcube (for subcubes of dimension ≤ 6 this is always possible). Any
obstruction is therefore global, and an UNSAT proof would need on the order
of 10^5 or more points of every weight.

The only reductions that make the exact solve tractable impose symmetry on F
(orbit-invariance under Aut(q)). That puts the problem back into the
block-symmetric or cyclic settings, which are already in the graveyard
(PRs #160 and #162).

Verdict: the truly non-symmetric d = 3, N = 28 probe is out of reach for exact
per-q search at this size. No capture, and nothing to verify.
