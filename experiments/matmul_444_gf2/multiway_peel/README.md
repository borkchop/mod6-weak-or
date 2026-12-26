# Lane C: multi-way collapse and subspace peeling for GF(2) `<4,4,4>`

Search for a bilinear rank `<= 46` algorithm for 4×4 matrix multiplication over GF(2).
The published upper bound is 47 (AlphaTensor 2022; Kauers–Moosbauer 2022).

## Independent verifier

```bash
python3 verify_gf2_444.py SCHEME
```

The verifier checks all 4096 Brent equations, 1000 random GF(2) matrix products, and the exact number of nonzero terms. It accepts Chen-style JSON or the engines' `.sch` hex format.

## Seeds

```bash
python3 load_seeds.py
```

This writes converted seeds under `seeds/` and copies source files into `/tmp/seeds/` when the upstream repositories are present under `/tmp/repos/`.

## Engines

```bash
make
./multiway_collapse --seeds seeds --seconds 1320 --threads 2 --ckpt checkpoints --out .
./peel_siege --seeds seeds --seconds 1320 --threads 2 --ckpt checkpoints --out .
```

- `multiway_collapse.cpp`: equal-factor cluster rank reduction, exact/heuristic subset collapses of size 3..6, flips, 2→3 expansions, same-rank rewrites, and isotropy walks.
- `peel_siege.cpp`: kill an A-subspace with p rank-1 terms, reduce the residual, and separately walk the AlphaTensor `<3,4,4>` rank-38 scheme.

A claimed rank `<= 46` is written only after the C++ Brent check, and must still pass `verify_gf2_444.py`.
