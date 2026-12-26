# R(6,6) lower-bound search on 102 vertices

Kalbfleisch's 1966 Paley graph of order 101 has no `K_6` and no independent set of size 6, so `R(6,6) >= 102`. A graph on 102 vertices with the same two forbidden substructures would prove `R(6,6) >= 103`.

This directory contains the search engine, two independent exact verifiers, and the best 102-vertex graphs found in this run.

## Result of this run

The bound `R(6,6) >= 103` was **not** obtained. The best 102-vertex graph is `data/best102.g6`:

| checker | n | edges | K_6 | I_6 | K_6+I_6 |
|---|---:|---:|---:|---:|---:|
| search engine | 102 | 2575 | 775 | 625 | 1400 |
| `verify_bk` | 102 | 2575 | 775 | 625 | 1400 |
| `verify.py` | 102 | 2575 | 775 | 625 | 1400 |

Both independent exact checkers agree that this graph still contains monochromatic 6-cliques, so no Leaps in Bounds YAML certificate is included.

Paley(101) itself is rechecked at `K_6 = I_6 = 0`. Adding one vertex to Paley(101) is UNSAT: MiniSat and CaDiCaL both report that no neighbourhood of a 102nd vertex keeps the graph free of `K_6` and independent 6-sets.

A concise search log is in `logs/SUMMARY.txt`.

## Method

The standing construction is Paley(101): vertices `Z/101Z`, edges on quadratic-residue differences. Both independent checkers confirm `K_6 = I_6 = 0` on that graph.

Search lanes used here:

1. **Paley(101) + 1 vertex.** The 101 neighbourhood bits of a new vertex were encoded as SAT: each Paley 5-clique forbids a monochromatic `K_6` through the new vertex, and each Paley independent 5-set forbids a monochromatic independent 6-set. MiniSat and CaDiCaL both return UNSAT. No 1-vertex extension of Paley(101) is a `(6,6)`-graph.
2. **Z_17-invariant 6-block circulants** on `6 x 17 = 102` vertices (303 orbit variables), then free-edge tabu/SA after releasing the symmetry.
3. **Non-abelian Cayley graphs** on the order-102 groups `D_102` (dihedral of order 102), `S_3 x Z_17`, and `Z_3 x D_17`, again followed by free-edge search.
4. **Unstructured escape** from Paley(101)+1 seeds: tabu/SA with 2-opt, vertex-star descent, LNS ruin-and-recreate, and high-temperature reheats.

Pure `Z_102` circulants and the 2-block / 3-block circulant families were piloted and dropped: they sat near 13,000-24,000 monochromatic `K_6`, far above the Paley(101)+1 basin.

A claim of `R(6,6) >= 103` is made only if a 102-vertex graph has score 0 under both `bin/verify_bk` (adjacency matrix + Bron-Kerbosch / bitmask clique count) and `verify.py` (standalone Python bitmask recursion).

## Build and run

```
make
./bin/search --mode selftest --outdir .
./bin/search --mode all --seconds 900 --threads 4 --load data/best102.g6 --outdir .
./bin/verify_bk data/best102.g6
python3 verify.py data/best102.g6
```

## Files

- `src/graph.hpp` — 2-word bitset graph, exact `K_6`/`I_6` count, incremental edge-flip delta
- `src/construct.hpp` — Paley, block circulants, Cayley graphs
- `src/search.cpp` — structured and unstructured search
- `src/verify_bk.cpp` — independent C++ verifier
- `verify.py` — independent Python verifier
- `data/best102.g6` — best 102-vertex graph from this run
- `logs/search.log` — search log
