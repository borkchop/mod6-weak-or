# Wave 38E: subgroup and multi-block weak-OR search

Target: a verified mod-6 weak-OR pair at degree 3 on `N >= 28`, or at
degree 4 on `N >= 37`. The standing finite ceilings are `N = 27` at
degree 3 and `N = 36` at degree 4.

No target witness was captured. Lean was not added.

A pair `(q, F)` is valid when `q` is multilinear over `F_2`, `F` is
multilinear over `F_3`, both have degree at most `d` and value 0 at the
origin, and every nonzero Boolean input has `q(x) != 0` or `F(x) != 0`.

## Verdict

**NO_CAPTURE.** The completed exact scans found no pair past the standing
ceilings. The unrestricted cube at `N = 28` and `N = 37`, and the
group-invariant families whose orbit census did not finish, remain
unresolved by this wave.

## Completed exact scans

Block-symmetric pairs were decided by a CaDiCaL encoding of the weight
lattice. Every listed partition is UNSAT.

| family | degree | N | shapes | result |
|---|---:|---:|---:|---|
| 2-block | 3 | 28 | 14 | UNSAT |
| 3-block | 3 | 28 | 65 | UNSAT |
| 4-block | 3 | 28 | 169 | UNSAT |
| 2-block | 4 | 37 | 18 | UNSAT |
| 3-block | 4 | 37 | 114 | UNSAT |

The same two-block degree-3 solver recovers a lattice witness at `N = 27`
for every split, which is the calibration check. That `N = 27` file is not
a new record.

The wreath actions `S_7 wr S_4` on four blocks of seven are restrictions of
the 4-block family already shown UNSAT at `7+7+7+7`.

## Not finished

The group census and CEGAR pass for `Z_28`, `F_29^*`, quadratic-residue
multipliers, `PSL(2,27)`, Paley `F_37`, and `S_4 wr S_7` was stopped at the
wall-clock cap before it printed a census. Those rows are not UNSAT claims.
The F-first streaming search and the unrestricted local search were not run.

## Verifier

```
g++ -O3 -std=c++17 -o /tmp/wave38e_verify experiments/wave38e/verify.cpp
/tmp/wave38e_verify
```

The checker rebuilds the degree-3 seed `q = e_1+e_2+e_3`,
`F = 2 e_2+e_3` and scans all `2^27` points. It checks the degree-4 seed
`q = e_1+e_2+e_3+e_4`, `F = e_2+e_3+e_4` on the weight lattice through
`N = 36` and on the full cube at `N = 12`. Tamper checks drop one seed
coefficient and rescan. The recorded output is:

```
VERIFIED 10/10
TAMPER_REJECTED 2/2
WITNESS_CAPTURED no
```

## Replay of the completed block scans

```
g++ -O3 -std=c++17 -o /tmp/wave38e_sat experiments/wave38e/search_sat.cpp
/tmp/wave38e_sat d3n28_3 /tmp/wave38e_satdir
/tmp/wave38e_sat d3n28_4 /tmp/wave38e_satdir
/tmp/wave38e_sat d4n37_2 /tmp/wave38e_satdir
/tmp/wave38e_sat d4n37_3 /tmp/wave38e_satdir
```

These commands need `/tmp/cadical-bin`. They are recorded for replay and
were not rerun after the cap.
