# Wave 54B experiments

Block-weight weak-OR search with optional graph and projective-incidence
support restrictions.

```bash
g++ -O3 -std=c++17 -o engine engine.cpp
g++ -O3 -std=c++17 -o sat_decide sat_decide.cpp
g++ -O3 -std=c++17 -o residue_search residue_search.cpp
g++ -O3 -std=c++17 -o wd wd.cpp
./wd 12
python3 ../../scripts/verify_wave54b.py
```

`sat_decide` expects a Kissat binary at `/tmp/kissat_bin`, or another
solver passed with `--cadical`. Witnesses live in `data/wave54b/`.
The write-up is `docs/WAVE54B_HYPERGRAPH_BLOCKS.md`.
