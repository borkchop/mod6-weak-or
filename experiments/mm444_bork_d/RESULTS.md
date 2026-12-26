# Lane D results

**Best independently verified rank: 47.** No rank `<= 46` scheme was found. The AlphaTensor witness `certificates/alphatensor_r47.json` passes 4096/4096 Brent equations and 10,000/10,000 random products.

## Pool

| Source | Count |
|---|---|
| Unique verified rank-47 schemes from PRs #226–#228 | 74 |
| New `GL(4,2)^3` sandwich presentations | 36 |
| New rank-47 schemes from rank-48 reductions | 7 |

Every stored rank-47 scheme in the PR pool is flip-free: no two terms share a `U`, `V`, or `W` factor. Classical plus-walks therefore cannot leave those schemes. Rank-48 Chen schemes do share factors; reduction plus plus-transitions recovered rank 47, and 7 of those schemes were absent from the existing pool.

## 2-term and 3-term deletion repairs

On the 74-scheme pool:

- pairs examined: 79,994
- triples examined: 1,199,910
- pairs with some flattening rank `< 2`: 0
- triples with every flattening rank `<= 2`: 0
- improvements: 0

Every pair and triple residual had tensor rank equal to the number of deleted terms, so neither repair can drop the scheme rank.

## Core compression

Primary mining kept 4,736 compressed cores, 1,184 for each `k ∈ {11,12,13,14}`. Flattening ranks of the kept residuals were all `<= k-1`, so flattening alone did not rule out a drop. Compression reduced the 4,096 Brent coordinates to the core volume `r_U * r_V * r_W`.

| k | cores | best min flattening | best core `(r_U, r_V, r_W)` | best volume | min flattening `<= 7` | `<= 6` |
|---|---|---|---|---|---|---|
| 11 | 1184 | 6 | `(8, 6, 8)` | 384 | 961 | 246 |
| 12 | 1184 | 6 | `(9, 6, 9)` | 486 | 621 | 81 |
| 13 | 1184 | 6 | `(12, 6, 10)` | 720 | 335 | 13 |
| 14 | 1184 | 7 | `(11, 7, 10)` | 770 | 74 | 0 |

The same miner on the 36 sandwich schemes produced 1,152 cores, again reaching min flattening 6 and volume 384. The 7 descent schemes produced 336 cores; the best `k = 11` min flattening was 6, with volume 540.

A sample reconstruction check: the first 11 terms of the AlphaTensor scheme compress to an `8 x 8 x 10` core, and the compressed factors rebuild that core exactly.

## Koszul lower bounds

Koszul flattenings were computed for every mined core. The implementation returns lower bound 1 on a rank-1 tensor and lower bound 3 on the `3 x 3 x 3` diagonal rank-3 tensor. On two primary-pool cores, an independent Python Koszul computation on the `U` mode matched the C++ bound.

A core with Koszul lower bound `>= k` cannot have rank `<= k-1`.

| Pool | cores | cannot drop (`lb >= k`) | still open |
|---|---|---|---|
| Primary 74 schemes | 4736 | 2842 | 1894 |
| Sandwich presentations | 1152 | 634 | 518 |
| Rank-48 descents | 336 | 322 | 14 |
| Total | 6224 | 3798 | 2426 |

Primary-pool Koszul lower bounds ranged from 10 to 14 and never exceeded `k`, which is consistent with the known `k`-term decomposition of each residual.

Primary-pool cores that Koszul proved cannot drop, by `k`:

| k | proved cannot drop | open |
|---|---|---|
| 11 | 1021 / 1184 | 163 |
| 12 | 791 / 1184 | 393 |
| 13 | 601 / 1184 | 583 |
| 14 | 429 / 1184 | 755 |

## SAT / XOR-SAT and mode-fixed search

CryptoMiniSat XOR-SAT self-tests passed on tiny cores: rank 1 and rank 2 decisions, including a Kissat cross-check. On the compressed `8 x 6 x 8` cores the same encoding did not recover even the known rank-11 decomposition within 20–90 seconds, so a timeout is inconclusive.

The decision campaign therefore sent SAT only at open cores, after the Koszul filter:

| Family | jobs | SAT | UNSAT | timeout |
|---|---|---|---|---|
| Free compressed core, rank `<= k-1` | 40 | 0 | 0 | 40 |
| Mode-fixed `U` library | 24 | 0 | 0 | 24 |

Jobs by `k`: 20 at `k = 11`, 20 at `k = 12`, 14 at `k = 13`, 10 at `k = 14`. No SAT model was returned, so no candidate needed the 4096-entry verifier. GF(2) ALS / hill-climb on the open cores also found 0 hits.

Counting the Koszul certificates as solved compressed-core problems:

- solved UNSAT by Koszul lower bound: 3798
- solved SAT: 0
- SAT timeout, still open: 2426 cores, of which 64 were given an explicit SAT timeout

## Conclusion

Subspace locking made `k = 11..14` residuals much smaller than the ambient `16 x 16 x 16` tensor, and Koszul flattenings closed 3798 of those compressed neighborhoods. The remaining open cores were not decided by SAT within the allotted timeouts. The best verified rank remains 47.
