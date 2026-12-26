# Covering code \(K_4(10,5)\)

Search for an original quaternary covering code of length 10, radius 5, and
size 51. The literature upper bound is \(K_4(10,5) \le 54\).

A 52-word covering is recorded here only as an audited reference construction.
It matches a previously posted certificate and is **not** the submission target.

## Best \(M = 51\) near-miss

`near_miss_q4_n10_R5_M51_holes4.txt` is a 51-word code with covering radius 6
and exactly 4 uncovered words:

```
1213032230
2311022301
2311022311
2311022321
```

The search path was:

1. Start from the earlier 7-hole code. Those 7 holes form a tight cluster.
2. Patch the cluster, delete a low-unique word, and re-anneal.
3. Cooler simulated annealing then reached 6, 5, and 4 holes.

No verified 51-word covering was found. CP-SAT LNS, WalkSAT-style weighted
search, \(Z_3\) orbit seeds, and \(12 \times 4 + 3\) coset seeds did not beat
4 holes.

## Search programs

- `solver.cpp`: verifier, simulated annealing, drop-repair
- `attack51.cpp`: weighted search with 2-word moves and ruin-and-recreate
- `lns_export.cpp` + `cpsat_refill.py` + `run_cpsat_lns.py`: CP-SAT LNS
- `walksat.cpp`: earlier weighted prototype
- `struct_seed.cpp`: \(Z_3\) and coset-plus-patch seeds
- `focus.cpp`, `repair.cpp`, `lns.cpp`: additional local search

## Reference 52-word audit

`witness_q4_n10_R5_M52.txt` is the union of 13 cosets of the quaternary
repetition code. Independent checks confirmed radius 5. The same 52 words
appear in `nondoli11/covering-code-records`.
