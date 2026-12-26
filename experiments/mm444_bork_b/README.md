# Lane B: higher-order multi-way collapse for GF(2) `<4,4,4>`

Search for an exact bilinear scheme of rank `<= 46` for 4×4 matrix multiplication over GF(2). The published upper bound is 47.

## What this lane does

`collapse_engine.cpp` is an OpenMP C++ engine compiled with `-O3 -march=native -fopenmp`. It loads the rank-47/48/49 schemes collected from PRs #226, #227 and #228, then applies exact local collapses:

- `4-to-3`: exhaustive 4-tuples; necessary screen is flattening rank `<= 3` and slice rank `<= 3`, then an exact rank decision on the restricted tensor.
- `5-to-3` and `5-to-4`: exhaustive 5-tuples with the same exact screen.
- `6-to-4` (and `6-to-3` on rank-47/49): exhaustive 6-tuples.
- `7-to-4` on rank-49 schemes: sampled, with flattening rank `<= 4`.

A collapse is accepted only when the replacement reconstructs the subset tensor and the full scheme still satisfies all 4096 Brent equations.

After the seed scans, the engine runs `47 -> 48 -> 49` plus-transition / flip walks biased toward 4/5/6-term subsets with small `dim(U)+dim(V)+dim(W)`, and fires the same exact collapsers.

`verify_gf2_444.py` is independent of the C++ engine. It checks 4096 Brent equations and 10,000 random GF(2) matrix products.

## Reproduce

```bash
# seeds/ is already populated from the prior PR schemes
make
./collapse_engine --selftest
OMP_NUM_THREADS=4 ./collapse_engine --seeds seeds --seconds 3600 --threads 4 --out . --ckpt checkpoints
python3 verify_gf2_444.py certificates/best_rank47.sch --products 10000
```

Results are in `RESULTS.md`, `logs/stats_combined.json`, and `logs/best_rank47_verify.json`.

The recorded search did not find rank `<= 46`. The best verified scheme is `certificates/best_rank47.sch`.
