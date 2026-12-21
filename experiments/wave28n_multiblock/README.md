# Wave 28N: nonlinear multi-block gadgets

Exact search for mod-6 weak-OR pairs invariant under
`S_{n1} × ⋯ × S_{nk}`, with nonlinear cross-block monomials of degree at
least 2. Linear single-bit coupling was excluded.

A pair is a binary `q` of degree `≤ d` and a ternary `F` of degree `≤ d`,
both with zero constant term. `bad = 0` means every nonempty input is a
non-zero of `q` or of `F`. Because the polynomials depend only on block
weights, it is enough to check every nonempty weight type.

## Verdict

No witness with `bad = 0` was captured at `d = 3`, `N ≥ 28` or at
`d = 4`, `N ≥ 37`. The completed searches do not improve the
Barrington–Beigel–Rudich `O(√N)` exponent.

The Lean theorem `BlockCap.weakOR_block_card_le_sharp` already caps
`h ≤ 3` block-invariant pairs of degree `< 2^k`. For `d = 3` this is
`N ≤ 27`. The computations below match that cap and extend the negative
result to every 4-block cubic partition through `N = 33`.

## Locked complete results

| Family | Range | Outcome |
| --- | --- | --- |
| Symmetric `d = 3` | `N = 1..30` | SAT through `N = 27`; UNSAT at `N = 28,29,30` |
| Symmetric `d = 4` | `N = 1..40` | SAT through `N = 36`; UNSAT at `N = 37..40` |
| 2-block `d = 3` | every split, `N = 26..30` | SAT at `N = 26,27`; UNSAT at `N = 28,29,30` |
| 2-block `d = 4` | every split, `N = 35..42` | SAT at `N = 35,36`; UNSAT at `N = 37..42` |
| 3-block `d = 3` | every split, `N = 28` | UNSAT (MiniSat). Also UNSAT by exact enumeration on `10+10+8`, `9+9+10`, `12+8+8`, `14+7+7`, `16+6+6` |
| 4-block `d = 3` | every split, `N = 28..33` | UNSAT (MiniSat) |
| 4-block `d = 3` | partial `N = 34` | 52 compositions UNSAT; scan stopped at the wall-clock cap |
| 3-block `d = 4` | every split, `N = 37..42` | UNSAT. The single MiniSat timeout `29+5+5` at `N = 39` was later UNSAT in 114s |
| 4-block `d = 4` | split `10+9+9+9`, `N = 37` | UNSAT |
| 5-block `d = 3` | split `6+6+6+5+5`, `N = 28` | UNSAT |

WalkSAT on the mission splits `7+7+7+7`, `10+8+6+4`, `9+9+7+3` at
`d = 3`, `N = 28` and on `12+12+13` at `d = 4`, `N = 37` found no
`bad = 0` assignment. Those runs are incomplete heuristics; the MiniSat
scans are the complete certificates for the families listed as UNSAT.

Z3 independently proved the 3-block instance `10+10+8`, `d = 3`,
`N = 28` UNSAT.

## Replay

```
python3 experiments/wave28n_multiblock/standalone_verify.py
```

The verifier rebuilds every locked witness from binomial products and
prints `VERIFIED 6/6`, `TAMPER_REJECTED`, `BBR_SANITY_OK` and
`B_SUM_GATE_OK`.

## Files

* `search.cpp`: exhaustive / backtracking / WalkSAT engine
* `cnf_search.cpp`: MiniSat encoding of the same invariant problem
* `scan_cnf.py`: composition scanner used for the complete UNSAT tables
* `standalone_verify.py`: independent witness and sanity checker
* `scan_*.log`, `walksat.log`: locked solver output
