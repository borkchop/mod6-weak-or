# Lane C: ⟨4,4,4⟩ over GF(2)

Target: an exact bilinear scheme of rank at most 46, beating the verified AlphaTensor rank-47 seed.

Result: no rank ≤ 46 scheme was found. The best verified rank in this lane is **47**. Every candidate check uses the independent verifier `verify_gf2_444.py`: all 4096 Brent equations and 10,000 random GF(2) products.

Singer `C_15`, `C_5 × Z_3`, and the mode-symmetry `S_3` families were dropped after the live course correction. They were not re-searched here.

## Verified controls

| Scheme | Rank | Brent | Random products |
| --- | ---: | --- | --- |
| AlphaTensor seed `seeds/alphatensor_r47.json` | 47 | 0/4096 | 0/10000 |
| Strassen 2×2 `seeds/strassen2x2_r7.json` | 7 | 0/64 | 0/1000 |
| AlphaTensor ⟨2,4,4⟩ `seeds/alphatensor_244_r26.json` | 26 | 0/1024 | 0/1000 |
| Strassen² `logs/strassen2_r49.json` | 49 | 0/4096 | 0/10000 |
| Best block composition `logs/block_best.json` | 49 | 0/4096 | 0/10000 |
| Half concatenations | 52 | 0/4096 | 0/10000 |

The C++ Brent counter in `gl_search` returns 0 on the rank-47 seed.

## Earlier algebraic families

### Block Strassen

The verified GL(2,2) sandwich orbit of Strassen has 36 schemes. Compositions stayed at rank 49:

- uniform outer×inner: 1,296 compositions, best rank 49
- two-family: 5,715,360 compositions, best rank 49
- three-family, all outers: 464,214,240 compositions, best rank 49
- random nonuniform: 500,000 compositions, best rank 49
- 200 sampled Brent checks: 0 failures
- local shorten of the best scheme: rank 49, Brent residual 0

No duplicate cancellation produced a rank drop below 49.

### Free and mode-symmetry SAT

CryptoMiniSat XOR, Kissat, and CaDiCaL all recovered a verified 2×2 rank-7 scheme. The same three solvers timed out on 2×2 rank 6 at 60s; CryptoMiniSat later proved 2×2 rank 6 UNSAT in 436.2s (`logs/sat_2x2_rank6.json`).

| Instance | Result |
| --- | --- |
| ⟨2,4,4⟩ rank 25 | TIMEOUT 93s |
| ⟨4,4,4⟩ free rank 46 | TIMEOUT 40.6s |
| mode-cyclic C3 rank 45 | TIMEOUT 40.3s |
| mode-cyclic C3 rank 48 | TIMEOUT 31.6s |
| transpose Z2 pure pairs, rank 46 | UNSAT 0.85s |

Kissat and CaDiCaL also returned UNSAT on the pure-pair Z2 rank-46 CNF.

### Transpose obstruction

There are 64 tau-fixed Brent equations, and 16 of them have target 1. A non-fixed transpose pair contributes 0 on those 16 equations. The identity was checked on 99,578 terms with 0 mismatches. A rank-46 scheme made only of non-fixed transpose pairs is impossible. A Z2-invariant rank-46 scheme needs an even number of tau-fixed terms.

### Mode-cyclic and Z2 ALS

20,000 trials each of C3 `1+15×3` and `4+14×3`, and of Z2 `2+22×2` and `4+21×2`, plus 2,000 pure Z2 pair trials, produced 0 solvable UV systems and 0 exact hits (`logs/als_summary.json`). A shorter C3 ALS run of 12 trials also had best Brent residual 4096.

### Half splitting and border lifting

⟨2,4,4⟩ and the cycled ⟨4,4,2⟩ seeds are valid at rank 26. Column and row concatenations are valid at rank 52. Shared identical terms, shared `(U,V)` pairs, and UV merges were all 0. Support-disjoint halves cannot supply the 6 shared multiplications needed to reach rank 46.

Dropping any one AlphaTensor term leaves Brent residual between 3 and 54, never 0. A 40-trial dual search at rank 46 found 0 hits; the best sampled residual sum was 235/512. Evaluating a hidden dropped term at ε=1 recovers the original rank-47 scheme. A 46-term dual degeneration lifts to at most 92 exact products by the recorded interpolation.

## GL(4,2) conjugation families

Conjugation `(U,V,W) ↦ (P^T U P^{-T}, P^T V P^{-T}, P^{-1} W P)` preserves Brent. This was checked on the rank-47 seed for the order-7 generator: the conjugated scheme has Brent residual 0.

| Family | Generator | Order | U/V centralizer | W centralizer |
| --- | --- | ---: | ---: | ---: |
| C7 | `diag(S_7, 1)`, `S_7` companion of `x^3+x+1` | 7 | 16 | 16 |
| Klein-4 | regular representation, `I⊗X`, `X⊗I` | 4 | 16 | 16 |
| D4 | Klein-4 plus the coordinate swap | 8 | 8 | 8 |
| C3a | `diag(C_3, I_2)`, `C_3` companion of `x^2+x+1` | 3 | 64 | 64 |
| C3b | `diag(C_3, C_3)` | 3 | 256 | 256 |

### Positive and negative controls

Each family has a known invariant scheme, verified with 4096 Brent equations and 10,000 products:

| Family | Control | Rank | Fixed terms | Orbits |
| --- | --- | ---: | ---: | --- |
| C7 | Reynolds average of the naive scheme | 344 | 1 | 49 of size 7 |
| Klein-4 | naive scheme | 64 | 0 | 16 of size 4 |
| D4 | naive scheme | 64 | 0 | 4 of size 4 and 6 of size 8 |
| C3a | Reynolds average of the naive scheme | 176 | 8 | 56 of size 3 |
| C3b | Reynolds average of the naive scheme | 192 | 0 | 64 of size 3 |

The orbit-reduced encoder was forced to each control. CryptoMiniSat XOR, Kissat, and CaDiCaL all returned SAT, and every decoded model passed Brent and 10,000 products. Flipping one bit of the first orbit representative made the forced instance UNSAT on CryptoMiniSat for every family.

The unforced ranks `53 = 7×7+4` and `60 = 8×7+4` were also submitted as higher-rank C7 probes. No C7 scheme of those ranks was known in advance, so those probes are searches, and the rank-344 forced instance is the C7 solver control.

D4 positive control initially expanded short orbits by the whole group of order 8. Two copies of each size-4 orbit cancel over GF(2), and the forced instance was UNSAT. The encoder was corrected to expand only distinct orbit images, after which all three solvers recovered the verified rank-64 scheme.

### Rank-46 SAT

Every unforced rank-46 instance below timed out on CryptoMiniSat XOR, Kissat, and CaDiCaL. Timeouts were 40s, except the C7 rank-46 jobs, which used 45s.

| Family | Ansatz | Expanded slots | Result |
| --- | --- | ---: | --- |
| C7 | 4 fixed + 6 orbits | 46 | TIMEOUT on all three solvers |
| C7 | 11 fixed + 5 orbits | 46 | TIMEOUT on all three solvers |
| C7 | 4 fixed + 7 orbits | 53 | TIMEOUT on all three solvers |
| C7 | 4 fixed + 8 orbits | 60 | TIMEOUT on all three solvers |
| Klein-4 | 2 fixed + 11 orbits | 46 | TIMEOUT on all three solvers |
| Klein-4 | 6 fixed + 10 orbits | 46 | TIMEOUT on all three solvers |
| C3a | 1+15×3, 4+14×3, 7+13×3 | 46 | TIMEOUT on all three solvers |
| C3b | 1+15×3, 4+14×3, 7+13×3 | 46 | TIMEOUT on all three solvers |

No SAT model was returned, so there is no rank-46 certificate from these encodings.

### Equivariant C++ search

`gl_search` samples fixed centralizer terms and orbit representatives, expands and cancels over GF(2), and scores the Brent residual. It also runs ALS on equivariant `(U,V)` samples and a hill climb. A hit requires Brent residual 0 and cancelled rank ≤ 46. No hit occurred, and no certificate was written.

| Family | Ansatz | Trials | ALS | Hill | Best Brent residual | Best cancelled rank | ALS solvable | Hits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| C7 | 4+6×7 | 2,000,000 | 20,000 | 400,000 | 1255 | 46 | 0 | 0 |
| C7 | 11+5×7 | 2,000,000 | 20,000 | 400,000 | 145 | 44 | 0 | 0 |
| C7 | 4+7×7 | 400,000 | 5,000 | 80,000 | 1472 | 53 | 0 | 0 |
| C7 | 4+8×7 | 400,000 | 5,000 | 80,000 | 1424 | 60 | 0 | 0 |
| Klein-4 | 2+11×4 | 2,000,000 | 20,000 | 400,000 | 1268 | 46 | 0 | 0 |
| Klein-4 | 6+10×4 | 2,000,000 | 20,000 | 400,000 | 1236 | 46 | 0 | 0 |
| D4 | 2 fixed + 5 orbits | 400,000 | 4,000 | 80,000 | 1320 | 42 | 0 | 0 |
| D4 | 6 fixed + 5 orbits | 400,000 | 4,000 | 80,000 | 1272 | 46 | 0 | 0 |
| C3a | 1+15×3 | 1,500,000 | 15,000 | 300,000 | 573 | 46 | 0 | 0 |
| C3a | 4+14×3 | 1,500,000 | 15,000 | 300,000 | 724 | 46 | 0 | 0 |
| C3a | 7+13×3 | 1,500,000 | 15,000 | 300,000 | 70 | 46 | 0 | 0 |
| C3b | 1+15×3 | 1,500,000 | 15,000 | 300,000 | 1651 | 46 | 0 | 0 |
| C3b | 4+14×3 | 1,500,000 | 15,000 | 300,000 | 1655 | 46 | 0 | 0 |
| C3b | 7+13×3 | 1,500,000 | 15,000 | 300,000 | 1656 | 46 | 0 | 0 |

The closest sampled residual is 70/4096, from C3a with 7 fixed terms and 13 orbits. That scheme is not a certificate.

## Conclusion

Best verified rank: 47. Certificate path for rank ≤ 46: none. The directory `certificates/` is empty.
