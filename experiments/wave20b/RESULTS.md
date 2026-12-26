# Wave 20b: d = 7, N = 78 and d = 4, N = 37

No verified capture. The searches below are block-quotient computations outside Lean.

## Seeds

* d = 4, N = 36: symmetric pair `q = e1+e2+e3+e4`, `F = e2+e3+e4`. `scripts/verify_wave20b.py` reports 0 violations.
* d = 7, N = 77: the Lean two-block record `(6, 71)` and eleven further two-block profiles found by the same quotient solver, plus the four-block witness `(26, 26, 13, 12)` from `claude/d7-k4to7-blocks`. Each seed has 0 quotient violations.

## Decided classes

Direct count-vector SAT, one instance per profile, no CEGIS master.

| degree | N | class | profiles | result |
|---|---:|---|---:|---|
| 4 | 37 | two-block, both blocks ≤ 36 | 18 | all UNSAT |
| 4 | 37 | three-block, every block ≤ 36 | 114 | all UNSAT |
| 4 | 37 | selected four-block | 5 | all UNSAT; the sweep hit the script cap before the remaining four-block profiles |
| 7 | 78 | two-block, both blocks ≤ 71 | 33 | all UNSAT. The 25 s sweep left `(7, 71)` UNKNOWN; a 50 s recheck returned UNSAT in 37 s. Also UNSAT: `(15, 63)`, `(16, 62)`, `(17, 61)` |
| 7 | 78 | singleton lift of each N = 77 two-block seed, seed slice frozen | 12 | all UNSAT |

A swap class larger than 36 at degree 4, or larger than 71 at degree 7, is already impossible: the restriction to that class would be a symmetric pair past `N_sym(4) = 36` or `N_sym(7) = 71`. The solver reproduced both symmetric bounds, and it reproduced SAT on `(6, 71)` and UNSAT on `(7, 71)`.

Free three-block solves at degree 7, including `(6, 71, 1)`, stayed UNKNOWN inside the per-instance budget. The four-block warm start from `(26, 26, 13, 12)` to `(26, 26, 13, 13)` did not finish.

## Verifier

```sh
python3 scripts/verify_wave20b.py
```
