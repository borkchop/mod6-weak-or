# Covering code \(K_4(10,5)\)

Search for an original quaternary covering code of length 10, radius 5, and
size 51. The literature upper bound is \(K_4(10,5) \le 54\).

A 52-word covering is recorded here only as an audited reference construction.
It matches a previously posted certificate and is **not** the submission target.

## Best \(M = 51\) near-miss

`near_miss_q4_n10_R5_M51_holes3.txt` is a 51-word code with covering radius 6
and exactly 3 uncovered words:

```
0133200103
0133200113
0133200133
```

The search path was:

1. Start from the 4-hole code.
2. Patch-and-delete produced an alternate 4-hole basin whose holes are the
   line `01332001{0,1,2,3}3`.
3. Low-temperature simulated annealing from the original 4-hole code reached
   3 holes. Further SA, ejection chains, and patch-and-delete did not reach 0.

No verified 51-word covering was found.

## Search programs

- `solver.cpp`: verifier and simulated annealing
- `push51.cpp`: threshold acceptance, great deluge, ejection chains
- `attack51.cpp`, `walksat.cpp`, `lns_export.cpp`, `cpsat_refill.py`
- `struct_seed.cpp`, `focus.cpp`, `repair.cpp`, `lns.cpp`

## Reference 52-word audit

`witness_q4_n10_R5_M52.txt` is the union of 13 cosets of the quaternary
repetition code. Independent checks confirmed radius 5. The same 52 words
appear in `nondoli11/covering-code-records`.
