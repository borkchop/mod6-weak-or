# Run ledger

Seed Q2 is (e₂, e₁). Seed Q3 is (e₁ + e₂ + e₃, 2e₂ + e₃). Costs count coefficients across both fields. Gate limits were 60 s, and each N = 28 limit was 30 s. All runs were local, with twins allowed.

An iteration is a completed master decision, including terminal UNSAT. Interrupted solves and failed temporary proposals do not count. Rows count distinct active point constraints after the last refinement, deduplicated by profile at the gates. CNF counts submitted clauses, in addition to one native cardinality constraint. Wall time includes master construction, all checks and independent verification on success. The sweep column gives the slowest exact candidate sweep, including process startup.

- G calibrated both gates.
- A started with an unrestricted solve and used the isolation cut.
- B added a first proposal on six sites before unrestricted solving.
- C added the projection cut through 69 and applied the k = 1 cut immediately.
- D added the tight cases through 71 and sparse proposals above 71.

Later runs retain the earlier improvements. Timeouts are included even when a subsequent cut resolves the budget. See [the proof](BOUND.md) for the scope of UNSAT.

| Run | d | N | Seed | k | Status | Iterations | Rows | CNF | Wall s | Max sweep s |
|:--|--:|--:|:--|--:|:--|--:|--:|--:|--:|--:|
| G1 | 2 | 10 | Q2 | 33 | SAT | 16 | 63 | 2,191 | 0.0824 | 0.0087 |
| G2 | 3 | 26 | Q3 | 601 | SAT | 11 | 34 | 20,993 | 3.0735 | 0.0401 |
| A1 | 2 | 10 | Q2 | 33 | SAT | 16 | 63 | 2,191 | 0.0745 | 0.0048 |
| A2 | 3 | 26 | Q3 | 601 | SAT | 11 | 34 | 20,993 | 2.9473 | 0.0366 |
| A3 | 3 | 28 | Q3 | 4 | UNSAT | 2 | 44 | 393,405 | 1.3147 | 0.0703 |
| A4 | 3 | 28 | Q3 | 6 | TIMEOUT | 0 | 28 | 386,617 | 30.0156 | – |
| A5 | 3 | 28 | Q3 | 8 | UNSAT | 2 | 44 | 393,354 | 1.0154 | 0.0787 |
| A6 | 3 | 28 | Q3 | 12 | UNSAT | 2 | 44 | 393,273 | 8.1311 | 0.085 |
| A7 | 3 | 28 | Q3 | 24 | UNSAT | 2 | 44 | 394,060 | 0.3253 | 0.0866 |
| B1 | 2 | 10 | Q2 | 33 | SAT | 16 | 63 | 2,191 | 0.0835 | 0.0086 |
| B2 | 3 | 26 | Q3 | 601 | SAT | 11 | 34 | 20,993 | 3.1761 | 0.0371 |
| B3 | 3 | 28 | Q3 | 1 | TIMEOUT | 0 | 28 | 386,617 | 30.0077 | – |
| B4 | 3 | 28 | Q3 | 2 | UNSAT | 2 | 44 | 393,363 | 0.3654 | 0.1057 |
| B5 | 3 | 28 | Q3 | 4 | UNSAT | 2 | 44 | 393,184 | 0.3986 | 0.0935 |
| B6 | 3 | 28 | Q3 | 6 | UNSAT | 2 | 44 | 390,787 | 0.3118 | 0.0638 |
| B7 | 3 | 28 | Q3 | 8 | UNSAT | 2 | 44 | 390,787 | 0.4571 | 0.1121 |
| B8 | 3 | 28 | Q3 | 12 | UNSAT | 2 | 44 | 391,675 | 0.4001 | 0.0821 |
| B9 | 3 | 28 | Q3 | 24 | UNSAT | 2 | 44 | 391,556 | 0.3290 | 0.1001 |
| C1 | 2 | 10 | Q2 | 33 | SAT | 16 | 63 | 2,191 | 0.0519 | 0.004 |
| C2 | 3 | 26 | Q3 | 601 | SAT | 11 | 34 | 20,993 | 2.9777 | 0.04 |
| C3 | 3 | 28 | Q3 | 1 | UNSAT | 1 | 28 | 390,299 | 0.2049 | – |
| C4 | 3 | 28 | Q3 | 32 | UNSAT | 2 | 44 | 391,416 | 0.3114 | 0.069 |
| C5 | 3 | 28 | Q3 | 48 | UNSAT | 2 | 44 | 391,588 | 0.3015 | 0.0666 |
| C6 | 3 | 28 | Q3 | 69 | UNSAT | 2 | 44 | 391,588 | 0.3130 | 0.0878 |
| C7 | 3 | 28 | Q3 | 70 | TIMEOUT | 4 | 92 | 391,565 | 30.0053 | 0.0858 |
| C8 | 3 | 28 | Q3 | 96 | TIMEOUT | 7 | 140 | 391,630 | 30.0029 | 0.1038 |
| C9 | 3 | 28 | Q3 | 256 | TIMEOUT | 2 | 60 | 388,426 | 30.0085 | 0.0785 |
| C10 | 3 | 28 | Q3 | 601 | TIMEOUT | 4 | 92 | 389,423 | 30.0063 | 0.0943 |
| D1 | 2 | 10 | Q2 | 33 | SAT | 16 | 63 | 2,191 | 0.0939 | 0.0231 |
| D2 | 3 | 26 | Q3 | 601 | SAT | 11 | 34 | 20,993 | 2.9961 | 0.0349 |
| D3 | 3 | 28 | Q3 | 4 | UNSAT | 2 | 44 | 393,184 | 0.3730 | 0.0809 |
| D4 | 3 | 28 | Q3 | 6 | UNSAT | 2 | 44 | 390,787 | 0.3117 | 0.0739 |
| D5 | 3 | 28 | Q3 | 8 | UNSAT | 2 | 44 | 390,787 | 0.4184 | 0.0852 |
| D6 | 3 | 28 | Q3 | 70 | UNSAT | 2 | 44 | 391,588 | 0.3041 | 0.0767 |
| D7 | 3 | 28 | Q3 | 71 | UNSAT | 2 | 44 | 391,588 | 0.2921 | 0.0635 |
| D8 | 3 | 28 | Q3 | 72 | TIMEOUT | 13 | 236 | 742,790 | 30.0031 | 0.0847 |
| D9 | 3 | 28 | Q3 | 96 | TIMEOUT | 32 | 540 | 1,210,939 | 30.0039 | 0.1219 |
| D10 | 3 | 28 | Q3 | 256 | TIMEOUT | 23 | 396 | 1,050,948 | 30.0108 | 0.118 |
| D11 | 3 | 28 | Q3 | 601 | TIMEOUT | 36 | 604 | 1,324,756 | 30.0104 | 0.1672 |
