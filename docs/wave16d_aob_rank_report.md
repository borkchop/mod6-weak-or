# Wave 16D: direct low-rank factorization of `A ∘ B = I_L`

All numbers in the verified tables were recomputed by `scripts/verify_wave16d.py` from the JSON factors `(U2, V2, U3, V3)`. The verifier rebuilds `A = U2 V2^T (mod 2)` and `B = U3 V3^T (mod 3)`, checks `A_ii = 1`, `B_ii = 1`, and `A_ij = 0` or `B_ij = 0` for every `i ≠ j`, and recomputes `rank_{F_2}(A)` and `rank_{F_3}(B)`. The run printed `VERIFIED 34/34` and `TAMPER_REJECTED 204/204`.

`A ∘ B = I_L` means the Hadamard product is the identity: both diagonals are 1, and every off-diagonal pair vanishes in at least one of the two fields. A `Z/6Z` matching-vector family yields such a pair after an affine conversion, but the factorization problem does not impose the matching-vector `S`-set or a shared ambient dimension.

## Product construction

For every pair of positive integers `(n, s)` the factors

- `U2 = V2` with row `(a, i)` equal to the standard basis vector `e_a` in `F_2^n`,
- `U3 = V3` with row `(a, i)` equal to the standard basis vector `e_i` in `F_3^s`,

give `A = I_n ⊗ J_s` over `F_2` and `B = J_n ⊗ I_s` over `F_3`, where `J` is the all-ones matrix. Then `L = n s`, `rank_{F_2}(A) = n`, and `rank_{F_3}(B) = s`. So `L = r_2 r_3` is always achievable. Witnesses `product_r2*_r3*.json` and `product_L*.json` were verified.

| factor widths `(r2, r3)` | verified `L` | verified ranks | `r2 * r3` |
| --- | ---: | --- | ---: |
| (4, 4) | 16 | (4, 4) | 16 |
| (5, 5) | 25 | (5, 5) | 25 |
| (6, 6) | 36 | (6, 6) | 36 |
| (7, 7) | 49 | (7, 7) | 49 |
| (8, 8) | 64 | (8, 8) | 64 |
| (6, 8) | 48 | (6, 8) | 48 |
| (8, 6) | 48 | (8, 6) | 48 |
| (9, 9) | 81 | (9, 9) | 81 |
| (10, 10) | 100 | (10, 10) | 100 |

The mixed-field identity `rank(A ∘ B) ≤ rank(A) rank(B)` does not apply, so `r2 * r3 ≥ L` is not a proved lower bound here. It is the value attained by this construction.

## Grolmusz / Barrington–Beigel–Rudich baseline

The symmetric BBR polynomial on the `h`-cube, with moduli `2^{k2}` and `3^{k3}` whose product exceeds `h`, converts to

- `A_ij = 1` iff `wt(x_i + x_j) ≡ 0 (mod 2^{k2})`,
- `B_ij = 1` iff `wt(x_i + x_j) ≡ 0 (mod 3^{k3})`.

Any set of distinct points is valid, because the only Hamming distance divisible by both moduli is 0. `scripts/grolmusz_wave16d.py` minimized `rank_{F_2}(A) + rank_{F_3}(B)` over the moduli, over `h` from `ceil(log2 L)` through `min(ceil(log2 L)+2, 8)`, and over these point sets: the full cube when `L` is a power of two, a coordinate subspace of size `L`, the `L` lowest-weight vectors, the lexicographic prefix, and 12 random samples on the smallest cubes (6 on larger ones). The winning ranks below are exact for those matrices. They are the best found by that enumeration, not a proof that no other Grolmusz point set does better.

| `L` | best found `(rank2, rank3)` | `rank2 * rank3` | parameters | product construction for the same `L` |
| ---: | --- | ---: | --- | --- |
| 16 | (2, 11) | 22 | `h=4`, moduli `(2, 3)`, full cube | (4, 4), product 16 |
| 24 | (2, 15) | 30 | `h=5`, moduli `(2, 3)`, lex prefix | (4, 6), product 24 |
| 32 | (2, 16) | 32 | `h=5`, moduli `(2, 3)`, full cube | (4, 8), product 32 |
| 48 | (12, 16) | 192 | `h=6`, moduli `(4, 3)`, low weight | (6, 8), product 48 |
| 64 | (12, 16) | 192 | `h=6`, moduli `(4, 3)`, full cube | (8, 8), product 64 |
| 96 | (16, 28) | 448 | `h=7`, moduli `(4, 3)`, lex prefix | (8, 12), product 96 |
| 128 | (16, 29) | 464 | `h=7`, moduli `(4, 3)`, full cube | (8, 16), product 128 |

On every requested `L`, the product construction has a strictly smaller rank product than the best Grolmusz pair found by this enumeration, except at `L = 32`, where Grolmusz gives `(2, 16)` and the product construction gives `(4, 8)`. Both have rank product 32. The Grolmusz witnesses are `grolmusz_L*.json` and `grolmusz_genuine_L*.json`.

Degenerate moduli, with one modulus equal to 1, recover the trivial pairs `(1, L)` and `(L, 1)`.

## Direct factorized search

`scripts/search_wave16d.cpp` (`g++ -O3`) searches atoms `(u2, v2, u3, v3)` with diagonal inner products 1. A feasible family is a clique in the compatibility graph. The search uses exact Bron–Kerbosch on the 144 atoms of width `(2, 2)`, greedy clique restarts when the atom list is small enough to enumerate, random atom growth otherwise, and simulated annealing with tabu plus an alternating exact-row optimizer that reassigns one factor row by enumerating every vector in `F_2^{r2}` or `F_3^{r3}`.

`scripts/cpsat_wave16d.py` solves the same clique problem with CP-SAT. CP-SAT returned `OPTIMAL`:

| widths | atoms | optimal `L` | `r2 * r3` |
| --- | ---: | ---: | ---: |
| (2, 2) | 144 | 4 | 4 |
| (3, 2) | 672 | 6 | 6 |
| (2, 3) | 1404 | 6 | 6 |

The C++ exact clique search independently returned `L = 4` for `(2, 2)` after 5562 Bron–Kerbosch nodes. The verified search witnesses are `search_r22_r32.json` (`L=4`), `search_r23_r32.json` (`L=6`), `search_r23_r33.json` (`L=9`), and `search_r24_r34.json` (`L=16`).

For `(3, 3)` and `(4, 4)` the heuristic search matched the product construction and did not produce a verified witness at `L = r2 * r3 + 1`. Those two lengths are lower bounds from explicit witnesses, not proved maxima. The remaining requested widths `(5, 5)`, `(6, 6)`, `(7, 7)`, `(8, 8)`, `(6, 8)`, `(8, 6)`, `(9, 9)`, and `(10, 10)` are witnessed at `L = r2 * r3` by the product construction. No verified witness in this wave has `L > rank_{F_2}(A) * rank_{F_3}(B)`.

## Reproduction

```bash
python3 scripts/grolmusz_wave16d.py
g++ -O3 -std=c++17 -o /tmp/search_wave16d scripts/search_wave16d.cpp
/tmp/search_wave16d --r2 2 --r3 2 --seconds 8 --out experiments/wave16d/witnesses
python3 scripts/cpsat_wave16d.py 2 2 25
python3 scripts/verify_wave16d.py
```

The verifier accepts an optional list of witness paths. With no arguments it checks every JSON file in `experiments/wave16d/witnesses/`.
