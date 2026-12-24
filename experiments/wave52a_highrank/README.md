# Wave 52A high-rank search

Search for `(d, s) = (2,2)` pairs at `N = 11` with symplectic rank(`h`) ≥ 4, and for the analogous `N = 14` (`d = 3`) and `N = 17` (`d = 4`) cells. Report: [`docs/WAVE52A_REPORT.md`](../../docs/WAVE52A_REPORT.md).

* `engine.c` — local search / exact `F_2` decoding
* `sat_fixed_h.py` — exact SAT for `F` given `h`
* `sat_cell.py` — full-cell SAT with rank and support constraints
* `structured.py` — high-rank `h` families
* `verify.py` — independent brute-force checker with tamper controls

No `N = 11`, `N = 14`, or `N = 17` witness was found. Near-misses are in `witnesses/`.
