# Wave 44: exact block-asymmetric weak-OR maxima at d = 6..9

## Question

PR #151 found a two-block weak-OR pair at d = 6 with N = 66, which beats the
symmetric value 62 by 4. Does that gain compound with d, so that N/d² climbs
past 2, or does it stay additive?

## Method

`mb_sat.py` is an exact decision procedure for block-symmetric pairs on a fixed
shape (n_1, ..., n_k). Here q and F are combinations of ∏ binom(a_i, e_i) with
1 ≤ Σe_i ≤ d. Lucas's theorem reduces the box to residue classes, and CaDiCaL
decides one clause per occurring (q-class, F-residue) pair.

- `climb.py d k N` raises N until every shape at that N is UNSAT.
- `level.py d k N [--resume LOG]` decides every shape at one N.
- `mb_anneal.cpp` is the earlier heuristic search. It is non-exhaustive and kept for reference.

Sanity checks:

- Symmetric W(3) = 27, W(6) = 62, W(7) = 71, W(8) = 80, W(9) = 151: SAT at W and UNSAT at W + 1.
- The d = 6 shape (4, 62) is SAT. The shapes (5, 62) and (4, 63) are UNSAT.

## Results: two blocks, every split decided

| d | symmetric W | two-block max N | witness shapes | gain | N/d² |
|---:|---:|---:|---|---:|---:|
| 6 | 62 | 66 | (4, 62) | +4 | 1.83 |
| 7 | 71 | 77 | (6, 71), (7, 70), (8, 69), (15, 62), (16, 61), (17, 60) | +6 | 1.57 |
| 8 | 80 | 88 | (8, 80), (17, 71), (26, 62), (35, 53), (44, 44) | +8 | 1.38 |
| 9 | 151 | 153 | (2, 151) | +2 | 1.89 |

At max + 1, every split is UNSAT. Open cloud PR #182 independently reports the
same maxima, plus d = 10 → 184, which equals the symmetric value.

**Verdict: the gain is additive (+O(d)) and does not compound.** N/d² stays
below 2 and falls with d, apart from d = 9, where the symmetric base is
itself unusually high.

## Three blocks at d = 6, N = 67

`level_d6_k3_N67.log`: all 374 three-block shapes are UNSAT; none is SAT.
The last two were decided by detached CaDiCaL runs: (4, 10, 53) in about 2.1 hours
and (4, 5, 58) in about 3.5 hours (58,487 variables, 151,756 clauses). The annealer
had reached 1 conflict on (4, 5, 58) but no solution. A third block adds nothing
at d = 6: N = 67 is excluded for every three-block shape.

## Verification

```bash
python3 scripts/verify_wave44.py
```

For each of the four stored witnesses (`data/wave44_twoblock_*.json`), the
verifier:

- recomputes `math.comb` on raw block weights over the full box;
- checks monomial validity and the absence of a common zero;
- counts single-coefficient tampers of q and of F that break the cover, and requires at least one of each.

Output: `VERIFIED`, `TAMPER_REJECTED`.

UNSAT results come from the solver and have no DRAT certificates.

## Non-symmetric d = 3 probe

See `NONSYMMETRIC_PROBE.md`. Exact per-q search with free F does not scale to
N = 28, and there is no capture.
