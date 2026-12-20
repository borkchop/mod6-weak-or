# d = 7 block ladder (k = 4..7), target N >= 78

The pass bar is N >= 78. Codex reports that the exact 2-block and 3-block maximum at d = 7 is 77.

## Engine

* `res_cnf.py` is a hierarchical residue-clause CNF for any number of blocks.
  * For d <= 7, `C(w, a)` mod 2 depends only on `w mod 8`, and mod 3 only on `w mod 9`.
  * So q and b are evaluated once per realized residue vector, through a shared
    block-by-block recurrence: XOR chains on the F_2 side, one-hot mod-3 adders on the F_3 side.
  * Every nonzero count vector then gives one binary clause `Q(w mod 8) OR NOT[B(w mod 9) = 0]`.
    This is exact, because all blocks are < 72.
* `solve.py` runs either of two engines:
  * `--engine cadical`: standalone CaDiCaL, with `--drat` for a drat-trim-checked proof;
  * `--engine cms`: CryptoMiniSat with native XOR / Gauss-Jordan on q.

  SAT models are exported as explicit F_2 / F_3 monomial coefficients to `witnesses/`. They then pass through
  `verify_witness.py`, a self-contained numpy brute force over all nonzero count vectors that also
  checks `1 <= |a| <= d`. That check gives `q(0) = b(0) = 0` and both degrees `<= d`.
* `validate_encoding.py` compares both engines against exhaustive enumeration of all (q, b) pairs.
  It covers 157 small (d, profile) cases (83 feasible / 74 infeasible), with 0 mismatches. The engine also
  reproduces the d = 6 results of `claude/d6-unbalanced-blocks`: (62) and (4,62) SAT; (63), (4,63),
  (4,5,58) and (22,22,23) UNSAT, all DRAT VERIFIED.

## Results (d = 7)

| profile | N | k | result | notes |
|---|---|---|---|---|
| (71) | 71 | 1 | SAT | `N_sym(7) = 71` (exhaustive over all 2^7 * 3^7 symmetric pairs); witness verified, 0 bad |
| (6, 71) | 77 | 2 | SAT | calibration; both engines; witness verified, 0 bad of 503 |
| (7, 71) | 78 | 2 | UNSAT | DRAT VERIFIED |
| (26, 26, 13, 12) | 77 | 4 | SAT | 16 s; witness verified, 0 bad of 132,677 |
| **(26, 26, 13, 13)** | **78** | 4 | **UNKNOWN** | 329 monomials/side, 142,883 count vectors, 90,094 vars / 524,890 clauses. Timed out: CaDiCaL default (3600 s), CaDiCaL `--unsat` (2700 s), Kissat (2400 s), CryptoMiniSat XOR/Gauss (2 threads, 1805 s wall) |

Not yet run: (26,26,17,17), (17,17,17,17,10), (13^6), (12^6,6).

Full log: `results.jsonl`.
