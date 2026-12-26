# Wave 13A: w=2 graph-cut top strike

**Verdict: KILL**

The w=2 cut / even-cross family does not beat Barrington–Beigel–Rudich’s `O(sqrt N)` upper bound on weak-OR mod 6. Completed exact searches keep `N` at `M+1`. The scaling note in the mission statement is the obstruction that matters for BBR: w=2 doubles the ternary degree, so a construction with `N = M+1` has a worse `d·K/N` ratio than the symmetric w=1 BBR baseline `N = M-1`. Beating BBR with this family needs `N >= 2M` (asymptotically `N = omega(M)`). The verified witnesses are `N = 7, 13, 25` at `M = 6, 12, 24`, all strictly below `2M = 12, 24, 48`.

No Lean was written. Every number below is from exhaustive enumeration, complete DFS, or an independent re-evaluation of a saved witness.

## Setup

A w=2 cut is

```
Q(x) = sum_i a_i x_i + sum_{i<j} b_ij (x_i XOR x_j)  (mod M),
```

with `M = 2^k 3^r`. If `Q(x) != 0 (mod M)` for every nonzero Boolean `x`, then

- `q(x) = [Q(x) != 0 mod 2^k]` has `deg_{F_2}(q) <= 2^k - 1`,
- `F(x) = [Q(x) != 0 mod 3^r]` has `deg_{F_3}(F) <= 2(3^r - 1)`,
- `(q, F)` is a weak-OR pair: both vanish at the origin, and no nonempty input is a common zero.

The mission polynomial `P(x) = [Q(x) == 0 mod 3^r]` is `1-F` on the cube and has the same nonconstant degree.

For even `M`, every even-cross quadratic `sum a_i x_i + sum c_ij x_i x_j` with `c_ij` even is exactly a w=2 cut: solve `-2 b_ij = c_ij` and absorb the weighted degrees into the linear coefficients. The verifier checks this identity on every `N <= 13` witness and on a random `M=12` instance.

## Verified witnesses

| M | N | construction | bad | deg q | deg F | d·K | 2M |
|---|---|---|---|---|---|---|---|
| 6 | 7 | 2-block `2+5`, `a=(0,1)`, `w=(4,2,2)` | 0 | 1 | 4 | 4 | 12 |
| 6 | 7 | second cut, pair `(0,1)` weight 1 | 0 | 1 | 4 | 4 | 12 |
| 12 | 13 | 2-block `2+11`, `a=(0,1)`, `w=(1,2,2)` | 0 | 3 | 4 | 12 | 24 |
| 24 | 25 | 2-block `2+23`, `a=(0,1)`, `w=(16,8,8)` | 0 | 7 | 4 | 28 | 48 |

Each `bad=0` claim was checked on all `2^N-1` nonzero inputs for `N<=13`, and on the exact 2-block count lattice for `N=25`. Degrees are the exact algebraic degrees of the Boolean functions, not the a-priori caps. Tampering any stored coefficient produces `bad>0`.

Reproduce:

```
python3 scripts/verify_wave13a.py
```

Expected tail: `VERIFIED 4/4` and `TAMPER_REJECTED 4/4`.

## M = 6: exact ceiling N = 7

Unrestricted w=2 cuts at `M=6` were decided by the CRT reduction: `Q mod 2` is an arbitrary linear form, recorded by the odd-singleton set `B`, and `Q mod 3` is an arbitrary quadratic over `F_3`. The cut never vanishes mod 6 iff every nonempty `S` with even `|S cap B|` has nonzero `F_3` quadratic value.

Complete DFS, one representative of each even-vertex count (even vertices placed last; coefficients unrestricted in `{0,1,2}`):

| N | result | nodes | time |
|---|---|---|---|
| 7 | SAT | — | 0.014 s |
| 8 | UNSAT | 498195 | 15.441 s |
| 9 | UNSAT | 573213 | 16.757 s |

`N >= 10` is impossible by restriction of an `N=8` instance. The same ceiling holds for even-cross quadratics, because that family equals the cut family at even `M`.

Supporting exhaustive scans:

- 2-block: max `N=7`; `N=8` UNSAT in 19 ms.
- 3-block at `N=8`: UNSAT, `100776960` parameter tuples, 103.811 s.
- One-vertex extension of the `N=7` 2-block witness: INFEASIBLE.

So `M=6` does not reach `N=8`, and in particular does not reach `2M=12`.

### Structural obstruction at M=6

The obstruction is the CRT split, not a failure of the degree caps. Any `M=6` cut induces a linear `q` over `F_2` and a quadratic `g` over `F_3`. On the even-parity slice of `B`, weak-OR forces `g != 0`. At `N=8` that slice is large enough that the complete `F_3` search finds no such `g`, for every choice of `B`. Equivalently: `Q mod 2` vanishes on a linear hyperplane (or on the whole cube), and `Q mod 3` cannot separate the remaining even-parity points once eight vertices are present.

## M = 12

The 2-block `2+11` witness gives `N=13` with `bad=0`, `deg q=3`, `deg F=4`. Exhaustive 2-block scan: max `N=13`; `N=14` UNSAT.

Selected 3-block partitions of 14:

- sizes `[1,1,12]`: INFEASIBLE
- sizes `[2,6,6]`: INFEASIBLE
- sizes `[2,4,8]`, `[3,3,8]`, `[4,4,6]`, `[4,5,5]`: CP-SAT UNKNOWN at 25 s

Unrestricted `N=14` (91 pair weights in `Z/12Z`) was not decided: CP-SAT returned UNKNOWN, and one-vertex extension of the `N=13` witness also returned UNKNOWN. Even if an unrestricted `N=14` cut exists, `14 < 2M = 24`, so it would still miss the BBR-beat threshold.

Hamming w=1 (`a_i=1`, `b=0`) remains valid at `N=11`.

## M = 24

The 2-block `2+23` witness gives `N=25` with `bad=0`, `deg q=7`, `deg F=4`.

2-block `N=26` was not fully closed inside the command time cap. CP-SAT proved INFEASIBLE for size pairs

```
(1,25), (2,24), (3,23), (4,22), (6,20), (12,14), (13,13)
```

and returned UNKNOWN for `(5,21), (7,19), (8,18), (9,17), (10,16), (11,15)`. No `N=26` 2-block witness was found.

3-block sizes `[2,12,12]` at `N=26`: INFEASIBLE. Other 3- and 4-block partitions of 26 returned UNKNOWN at 12 s. No multi-block witness with `N>25` was verified. The targets `N=30,36,48` were not reached.

## BBR comparison

Symmetric w=1 BBR uses `N = M-1` with degrees `2^k-1` and `3^r-1`. The w=2 family pays a doubled ternary degree. At the verified points:

| M | N | d | K | d K / N | vs 2M |
|---|---|---|---|---|---|
| 6 | 7 | 1 | 4 | 0.571 | 7 < 12 |
| 12 | 13 | 3 | 4 | 0.923 | 13 < 24 |
| 24 | 25 | 7 | 4 | 1.120 | 25 < 48 |

These ratios do not improve on the BBR scale `d = O(sqrt N)`. An ADVANCE would have required a verified witness with `N >= 2M` and the promised degree caps. That witness was not found. At `M=6` the family is exactly capped at `N=7`.

## Files

- `scripts/wave13a_engine.cpp` — evaluation, 2/3-block scans, local search
- `scripts/wave13a_m6_exact.cpp` — complete M=6 CRT DFS
- `scripts/wave13a_cpsat.py` — CP-SAT models for cuts, even-cross forms, and k-blocks
- `scripts/wave13a_extend_cpsat.py` — one-vertex extension
- `scripts/verify_wave13a.py` — standalone verifier
- `results/wave13a_results.json` — witnesses and search ledger
