# K_4(9,2) covering-code search

Self-contained search for a quaternary covering code of length 9 and radius 2
with at most 1023 words. The standing upper bound is `K_4(9,2) <= 1024`
(Östergård 1999). The current lower bound is 775 (Gijswijt–Polak 2026).

## Layout

- `verify_covering.py` — independent verifier (ball marking + Hamming BFS)
- `construct_seeds.py` — octacode, extensions, `F_4`-linear seed, slice permutations
- `search.cpp` — Marosi local search and truncated-Yates LNS
- `orbit_search.py` — orbit-union search under `C_9` and `PSL(2,8)`
- `hole_slice.py` / `hole_search.py` — partial-slice repair of the extended octacode
- `seeds/` — verified `M = 1024` covering codes
- `REPORT.md` — outcome of this run

## Verify

```bash
python3 verify_covering.py --self-test
python3 verify_covering.py --n 9 --R 2 --code seeds/seed_octacode_ext_M1024.txt --expect-M 1024
make test
```

A claimed improvement is accepted only when `verify_covering.py` reports
0 uncovered words out of 262144 and the deletion negative control fails to
remain a cover after removing a sole coverer.
