# Covering code search for \(K_2(14,2)\)

Search for a binary covering code of length 14 and radius 2 with at most 247
words, beating the 2006 upper bound 248.

The 20-year bound was **not** broken in this run. The best near-cover stored
here has **247 words and 30 holes**. No Leaps in Bounds YAML certificate is
included.

## Layout

| File | Role |
|---|---|
| `search.cpp` | Bit-packed SA / LNS / matrix-method search |
| `verify_bfs.cpp` | Independent C++ hypercube BFS checker |
| `verify.py` | Independent Python Hamming-distance checker |
| `cpsat_repair.py` | CP-SAT LNS / drop-repair |
| `matrix_cpsat.py` | Exact matrix-method CP-SAT |
| `matrix_min.py` | Minimize syndrome dominating sets |
| `sat_cover.py` | Glucose SAT encodings |
| `REPORT.md` | Exact numbers and search log |
| `data/artifacts/` | Seeds, near-covers, verifier output |

## Build and check

```bash
make
./search seeds
./verify_bfs data/artifacts/seed_248.txt
python3 verify.py data/artifacts/seed_248.txt
./verify_bfs data/artifacts/near_cover_247_holes30.txt
python3 verify.py data/artifacts/near_cover_247_holes30.txt
```

A covering is claimed only if **both** checkers report `uncovered: 0` on all
\(2^{14}=16384\) words.
