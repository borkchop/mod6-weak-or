# Search for a ternary covering code beating K_3(12,5) <= 54

This directory searches for a code `C ⊆ {0,1,2}^12` with covering radius 5
and `|C| <= 53`. The standing upper bound is 54 (Lahtinen 1960; checked
construction on Leaps in Bounds as two cosets of a linear `[12,3]_3` code).
The standing lower bound is 21 (Gijswijt–Polak 2025).

A claimed improvement is valid only after both independent checkers report
`uncovered=0`:

```bash
./verify_bfs data/CODE.txt 53
python3 verify.py data/CODE.txt --expect-m 53
```

## Build

```bash
make -j4
```

## Known 54-word code

```bash
./search known54 data/known54.txt
./verify_bfs data/known54.txt 54
python3 verify.py data/known54.txt --expect-m 54
```

Dropping any one word leaves exactly 252 uncovered points. Every word of
the 54-code has private coverage 252. No 1-swap of the resulting 53-word
code reduces that hole count.

## Search programs

| Program | Role |
|---|---|
| `search` | Matrix-method coset unions, piecewise-constant codes, ADS seeds, drop statistics |
| `fast_search` | Unrestricted / scalar-orbit / seeded SA |
| `classic_sa` | Hole-driven simulated annealing |
| `lns` | Ruin-and-recreate |
| `ils` | Iterated local search |
| `patch` | Greedy free-word patch of a near cover |
| `pool_search` | Restricted selection from a candidate pool |
| `verify_bfs` | Independent C++ exhaustive checker |
| `verify.py` | Independent Python/NumPy exhaustive checker |
| `cpsat_local.py` | CP-SAT set cover in a local candidate pool |
| `lns_cpsat.py` | CP-SAT LNS on hole neighbourhoods |

## Status

No code of size `M <= 53` with covering radius 5 has been verified in this
directory. The closest unrestricted near-cover obtained here is the
54-word construction with one word deleted: `M=53`, 252 holes.
