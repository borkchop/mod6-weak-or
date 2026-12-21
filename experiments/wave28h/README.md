# Wave 28H: transitive-group siege on the BBR exponent

Target: an explicit non-symmetric mod-6 weak-OR pair with `bad = 0` at
`d = 3`, `N >= 28` or `d = 4`, `N >= 37`. No such witness was captured.

The search used group-invariant monomial orbits, exhaustive occupancy
enumeration on the two wreath products, Kissat CEGAR on the remaining
listed actions, and the `AGL(1, 37)` order-3 collapse. All searches were
stopped at the wall-clock cap. Incomplete solver runs are recorded as
`UNKNOWN`, never as UNSAT.

## Locked verdicts

| Instance | Degree | Result |
|---|---:|---|
| `S_4 wr S_7` on 28 points | 3 | exhaustive, 0 survivors |
| `S_7 wr S_4` on 28 points | 3 | exhaustive, 0 survivors |
| `PGL(2, 7)` on pairs, `N = 28` | 3 | Kissat UNSAT |
| `PSp(4, 3)` on 40 points | 4 | Kissat UNSAT |
| `PSL(2, 7)` on pairs, `N = 28` | 3 | UNKNOWN at the cap |
| `D_28`, `N = 28` | 3 | UNKNOWN at the cap |
| `AGL(1, 37)`, `N = 37` | 4 | H3 collapse to 256 `q`; F-search incomplete |
| `AGL(1, 41)`, `N = 41` | 4 | UNKNOWN at the cap |
| `AGL(1, 47)`, `N = 47` | 4 | UNKNOWN at the cap |

Prior repository exclusions still stand for the `N = 28` actions
`PSL(2, 8)`, `PGL(2, 7)`, and the Fano model of `PSL(2, 7)`. The
symmetric `d = 3` pair remains valid at `N = 27` and fails at `N = 28`.

`AGL(1, 37)` H3 replay: 1,365 cycle unions, 117 unique forced `q`
rows, rank 56, free dimension 8, 256 admissible `q`. The subsequent
`F` scan was terminated before any candidate finished.

## Replay

```
python3 -B experiments/wave28h/verify.py
```

The verifier rechecks the BBR `N = 27` pair, the encoder sanity
witnesses, the two wreath occupancy censuses, the recorded UNSAT
lines, and the 256-row `AGL(1, 37)` list. It prints `VERIFIED 5/5`,
`TAMPER_REJECTED`, `BBR_SANITY_OK`, and `B_SUM_GATE_OK`.
