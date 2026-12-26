# Lane E: cold-start descent and unseeded rank-46 ALS for `<4,4,4>` over GF(2)

Search for a rank `<= 46` bilinear scheme, or a sixth `GL(4,2)^3 / S_3` rank-47
isomorphism class, **without** seeding from AlphaTensor or Chen rank-47 schemes.

Published upper bound: 47. PR #232 harvested 117,056 rank-47 schemes, all in the
same five neighbor-rank classes. Those five fingerprints live in
`fingerprints/known5.txt` and are used only as class labels.

## Two engines

1. **Cold-start descent** (`coldstart.cpp`), capped at a few minutes.
   Independent seeds: schoolbook rank 64, Strassen-squared rank 49,
   Strassen-squared plus three splits (rank 52), and two copies of a
   Strassen `<4,4,2>` composition (rank 56; a public rank-26 `<4,4,2>` was
   not assumed). Every trajectory begins with a fresh random `GL(4,2)^3`
   basis change. Rank drops use flips, valid 2-to-3 clustering rewrites,
   3-to-2 / 4-to-3 collapses, and MiniSat 8-to-7 / 7-to-6 local search.

2. **Unseeded alternating exact factorization at rank 46** (`als46.cpp`),
   the main compute. `U,V` start as random sparse/dense full-rank matrices,
   a schoolbook 46-subset, a punctured Strassen-squared scheme, or an
   `M_2(F_4)` ansatz. Given `(U,V)`, sixteen `256 x 46` systems recover `W`.
   The walk cycles `W -> U -> V`, with information-set / greedy residual
   minimization, residual rank-1 replacement, and a flattening-rank guard
   that rejects collapse toward the zero tensor.

A rank-`<= 46` candidate is accepted only after exact 4096-entry Brent
verification and 10,000 random GF(2) matrix products.

## Build and run

```bash
make
./coldstart --selftest
./als46 --selftest
./coldstart --seconds 390 --threads 4 --out .
./als46 --seconds 2400 --threads 4 --out .
python3 verify_gf2_444.py --products 10000 certs/VERIFIED_RANK_46.sch   # only if present
```

Requires `g++` with OpenMP and `minisat`.

See `RESULTS.md` for the run report. Rank 46 was not found.
