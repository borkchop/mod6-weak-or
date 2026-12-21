# Wave 34B orbit-union search

Translated `S_m` orbit unions for `Z/6Z` matching vectors.

```bash
g++ -O3 -march=native -fopenmp -std=c++17 orbit_search.cpp -o orbit_search
g++ -O3 -march=native -fopenmp -std=c++17 high_weight.cpp -o high_weight
g++ -O3 -march=native -std=c++17 materialize.cpp -o materialize
g++ -O3 -march=native -std=c++17 verify_family.cpp -o verify_family
g++ -O3 -march=native -std=c++17 ruin_recreate.cpp -o ruin_recreate

./orbit_search 17 5 62 90000 1 5000
./high_weight 17 6 8 62 150000 1
python3 scale_check.py
python3 cover.py
python3 ../../scripts/verify_wave34b.py
```

The stored witnesses in `out/` are rebuilt from the patterns in
`scripts/verify_wave34b.py`.
