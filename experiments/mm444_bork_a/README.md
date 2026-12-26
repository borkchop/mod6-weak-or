# Lane A: rank-47 basin harvester for `<4,4,4>` over GF(2)

Search for a rank `<= 46` bilinear scheme for 4×4 matrix multiplication over GF(2),
and harvest a diverse pool of verified rank-47 schemes whose single-term deletions
have small Brent residual weight. Those schemes are intended as seeds for later
SAT large-neighborhood search.

The published upper bound is 47 (AlphaTensor / Kauers–Moosbauer, 2022).

## What this directory contains

- `gf2.hpp` — bit-packed GF(2) Brent checker, flips, Arai plus-transitions,
  splits, multi-way collapses, and `GL(4,2)^3` / `S_3` isotropy.
- `harvest.cpp` — OpenMP basin-hopping engine.
- `verify_gf2_444.py` — independent verifier: all 4096 Brent equations and
  random matrix products (10,000 on any rank-46 certificate).
- `collect_seeds.py` — loads verified rank-47/48 schemes from PRs #226/#227/#228
  and, when present, Chen's public catalogue.
- `seeds/` — compact verified seed JSONL.
- `pool/` — harvested rank-47 schemes.
- `summary.json`, `RESULTS.md` — run report.

## Build and run

```bash
make
./harvest --selftest
python3 collect_seeds.py
./harvest --seconds 1200 --threads 4 --seeds seeds --out .
./harvest --seconds 600 --threads 4 --seeds seeds --out . \
  --resume-pool pool/rank47_pool.jsonl --skip-collapse --class-hunt
./verify_pool pool/rank47_pool.jsonl
./classify_pool seeds/rank47.jsonl pool/rank47_pool.jsonl
python3 verify_gf2_444.py --quiet certs/best_rank47.sch
```

A rank-46 candidate is accepted only after:

1. exact 4096-entry GF(2) Brent verification (0 residual), and
2. 10,000 randomized 4×4 GF(2) matrix multiplications.

## Scoring

For a verified rank-47 scheme, deleting one term leaves residual tensor
`U_i ⊗ V_i ⊗ W_i`, whose Hamming weight is `popcount(U_i) popcount(V_i) popcount(W_i)`.
The engine also records the minimum 2-term deletion residual weight and a
linear-subspace sharing score `dim span(U)+dim span(V)+dim span(W)` on subsets
of 8–12 terms.

Isomorphism classes are tracked with a `GL(4,2)^3 / S_3` neighbor-rank
signature: for each term, the histogram of pair-sum ranks to the other terms
on each axis, canonicalized under axis permutation. `classify_pool` recomputes
that signature on a JSONL pool.
