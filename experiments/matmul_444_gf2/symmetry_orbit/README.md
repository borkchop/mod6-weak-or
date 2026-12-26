# Symmetry-orbit siege for `<4,4,4>` over GF(2)

Lane B search for a bilinear matrix-multiplication scheme of rank `<= 46`
over `F_2`. The 2022 record is rank 47 (AlphaTensor; Kauers–Moosbauer).

## Independent verifier

```bash
python3 verify_gf2_444.py path/to/scheme.json
python3 verify_gf2_444.py path/to/scheme.txt
```

The verifier checks all 4096 Brent equations, 1000 random 4×4 products, and
the exact number of nonzero triples.

## Build and run

```bash
python3 seeds.py --seed-root /tmp/seeds/tensor-rank-4x4 --out seeds
make
./orbit_search --seeds seeds --selftest
./orbit_search --seeds seeds --out checkpoints --seconds 1500 --threads 4
python3 sat_complete.py seeds/chen/known/alphatensor_r47.txt --mode als
python3 scan_rank1.py --seeds seeds/chen/known --max-rank 47 --max-drop 2
```

See `RESULTS.md` for the verified outcome of this run.
