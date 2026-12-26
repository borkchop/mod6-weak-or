# `K_4(8,3)` covering-code search

Search for a quaternary covering code of length 8 and radius 3 with at most 95 words, beating the 1991 upper bound `K_4(8,3) <= 96`.

## Layout

- `verify.py`: standalone Python checker (exact Hamming distance and BFS).
- `src/verify.cpp`: independent C++ checker (ball marking and BFS).
- `src/engine.cpp`, `src/sa95.cpp`, `src/repair.cpp`, `src/setcover.cpp`: search and repair engines.
- `cpsat_palette.py`, `cpsat_repair.py`, `palette_search.py`: CP-SAT and palette local search.
- `seeds/keri96.txt`: published 96-word covering from Kéri's tables, used only as a seed.
- `nearcover_M95_holes183.txt`: best 95-word near-cover from this run.
- `REPORT.md`: exact numbers.

## Check

```bash
make test
./verify_cpp --expect-m 96 --negative-control seeds/keri96.txt
python3 verify.py --expect-m 96 --negative-control seeds/keri96.txt
./verify_cpp --expect-m 95 nearcover_M95_holes183.txt   # reports 183 holes
python3 verify.py --expect-m 95 nearcover_M95_holes183.txt
```
