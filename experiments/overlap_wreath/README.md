# Overlapping partitions, wreath products, cyclic/dihedral symmetry

Goal: find a symmetry class that beats the shared-partition block maxima. The targets are
d = 2 (N >= 11), d = 3 (N >= 28), d = 6 (N >= 67) and d = 7 (N >= 78).

**Verdict: nothing beats the block maxima.** Every decided instance at or above each bar is UNSAT.
The open items are listed under Results.

## Containment

Suppose q is symmetric on partition P and b on partition Q. Then both are also symmetric on the
cells of the common refinement P ∧ Q. So:

* an overlapping (P, Q) family is a subfamily of the shared-block family on its cell profile;
* the wreath product S_a ≀ S_b (a interchangeable blocks of size b) is a subfamily of the
  a-block profile (b, ..., b);
* an asymmetric wreath (q and b with different wreath structures) is a subfamily of an overlapping
  family.

These families can therefore only win where the shared-block problem on their cells is still open.
Because the families are smaller, their instances are much easier: all the d = 6 2×2 overlaps
solve in milliseconds. That includes the cell profiles of the d = 6 4-block (1, ≡2, ≡2, ≡2)
profiles that timed out in `claude/d6-unbalanced-blocks`. Cyclic and dihedral symmetry are not
block subfamilies.

## Results

| family | d | N | instances | result |
|---|---|---|---|---|
| overlap, 2×2 cells (all ≥ 1) | 6 | 67 | 11,078 canonical | **all UNSAT** (136 s total) |
| overlap, 2×2 cells (all ≥ 1) | 7 | 78 | 17,283 canonical | **all UNSAT** (395 s, slowest 0.3 s) |
| overlap, ≥ 6 nonzero cells: 2×3, 3×2, 2×4, 4×2, 3×3, 3×4, 4×3 | 2 | 11 | 6,637 canonical | all UNSAT |
| overlap, 2×3 and 3×2 (all cells ≥ 1) | 3 | 28 | 6,916 + 6,916 | all UNSAT |
| overlap, 2×4 (≥ 6 nonzero cells) | 3 | 28 | 78,984 of 114,636 | all UNSAT so far (stopped) |
| overlap, 4×2 | 3 | 28 | – | not run (stopped) |
| overlap, 2×2 (sanity) | 2 | 10 | 49 | 21 SAT (= block max 10; for example P = (2,8), Q = (5,5)); witnesses verified on all 1023 inputs |
| wreath S_6≀S_2, S_3≀S_4, S_4≀S_3 (blocks×size 6×2, 3×4, 4×3) | 2 | 12 | 3 | UNSAT; forced common zero at the full set |
| wreath 7×4, 4×7, 14×2, 2×14 | 3 | 28 | 4 | UNSAT |
| wreath 5×6, 6×5, 10×3, 3×10, 15×2, 2×15 | 3 | 30 | 6 | UNSAT |
| wreath S_10≀S_8 (10 blocks of 8) | 7 | 80 | 1 | UNSAT, no solver needed: forced common zero at nine full blocks (72 points) |
| wreath S_8≀S_10 (8 blocks of 10) | 7 | 80 | 1 | UNSAT, no solver needed: forced common zero at eight blocks of 9 (72 points) |
| Z_N and D_N | 2 | 11, 12 | 4 | UNSAT (N = 10 SAT; N = 9 UNSAT) |
| Z_28 | 3 | 28 | 1 | **UNKNOWN**: the exact CEGAR run hit its 2400 s limit and was stopped |
| D_28 | 3 | 28 | 1 | **UNKNOWN**: stopped by request |

The forced-zero certificates come from `wreath_forced_zero.py`. Each one is a nonzero input class
at which every invariant basis function m_λ is ≡ 0 mod 6, checked by direct summation over part
placements. This is the lcm(8, 9) = 72 orbit-divisibility barrier: any invariant set of 72
points built from whole 8-blocks or 9-blocks gives a forced common zero.

## Files

* `pq_cnf.py`: overlapping-partition encoder. It reuses the residue recurrence of `res_cnf.py`
  (from `claude/d7-k4to7-blocks`) on P for q and on Q for b. Every nonzero cell-count matrix gives
  one clause on the pair (P-counts mod 8, Q-counts mod 9).
* `sweep_pq.py`: exhaustive canonical sweep, up to row and column permutation, using CaDiCaL.
  Results are in `results_pq.tsv.gz`.
* `wreath.py`: wreath encoder. Basis m_λ is evaluated by a generating-function product mod 6
  over the nonzero count multisets. Results are in `results_wreath.jsonl`.
* `cyclic.py` and `zeta_check.c`: Z_N / D_N CEGAR. Each candidate is accepted only if the C
  subset-sum transform finds 0 violations over all 2^N inputs. Results are in `results_cyclic.jsonl`.

Checks run on the engines and verifiers:

* `validate_pq.py`: 1,984 small overlapping cell matrices against exhaustive enumeration of all
  (q, b) and all Boolean inputs (1,227 feasible / 757 infeasible), 0 mismatches.
* `validate_wreath.py`: 126 wreath cases against exhaustive enumeration (69 / 57), 0 mismatches.
* `verify_pq.py` and `verify_wreath.py` are the independent verification gates. They expand the
  polynomials to explicit monomials, check 1 <= |a| <= d (so q(0) = b(0) = 0 and both degrees are
  <= d), and evaluate on all Boolean inputs (N <= 26 / 24) or all count classes.
* `verify_pq.py` rejects a tampered witness (165 violations).

The SAT witnesses in `witnesses/` are all at or below the bars (N <= 10 at d = 2). Each was
verified with 0 violations.
