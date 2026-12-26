# K_4(8,3) covering-code search

Search for a quaternary covering code in `Z_4^8` with covering radius 3 and
size `M <= 95`, beating the 1991 upper bound `K_4(8,3) <= 96`.

## Layout

- `verify_covering.py` — independent verifier (ball marking + exact distance)
- `src/cover_engine.cpp` — focused local search, Yates LNS, four search lanes
- `scripts/run_lanes.sh` — build and run the four lanes
- `REPORT.md` — numerical results and verification output

## Reproduce

```bash
make engine
./cover_engine --self-test
python3 verify_covering.py --self-test
./cover_engine --lane 3 --M 95 --seconds 120 --seed 1 --out candidates/lane3.txt
python3 verify_covering.py candidates/lane3.txt --n 8 --R 3 --negative-control
```

A claimed improvement is accepted only when the verifier reports 0 uncovered
words out of 65,536 and every single-word deletion leaves uncovered words.
