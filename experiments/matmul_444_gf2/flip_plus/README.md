# GF(2) `<4,4,4>` plus-transition flip-graph siege

Lane A search for a rank `<= 46` bilinear matrix-multiplication scheme over `F_2`.
The published record is rank 47 (AlphaTensor 2022; Kauers–Moosbauer 2022).

## Exact verifier

```bash
python3 verify_gf2_444.py seeds/rank47.jsonl
```

The verifier checks all 4,096 Brent equations over GF(2), 1,000 random 4×4 products,
and the exact number of nonzero terms.

## Seeds

External repositories are cloned under `/tmp/seeds/` and are not committed.
`parse_seeds.py` writes compact bitmask seeds into `seeds/`.

## Engine

```bash
make
./flip_plus_siege --selftest
OMP_NUM_THREADS=4 ./flip_plus_siege --seconds 1320 --seed-dir seeds --out logs
```

The engine implements GF(2) flips, rank-reducing bucket decompositions, Arai
plus-transitions, term splits, canceling-pair insertions, and random
`GL_4(F_2)^3` sandwich / transpose / cycle perturbations.
