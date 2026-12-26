# Lane B results: symmetry-orbit search for `<4,4,4>` over GF(2)

**Outcome: rank 46 was not found.** The 2022 record of rank 47 stands for this run.
No file `VERIFIED_RANK_46_GF2.json` was written, because no candidate passed the independent verifier.

Date of run: 2026-12-26. Hardware: 4× Intel Xeon cores, OpenMP. Search wall time: **1500 s**.

## Independent verifier

`verify_gf2_444.py` checks:

1. exact rank = number of triples with all three factors nonzero
2. all **4096** Brent equations over GF(2)
3. **1000** random 4×4 × 4×4 products against schoolbook multiplication

Positive controls, all `VALID`:

| Scheme | Rank | Brent | Random MM |
|---|---:|---|---|
| Independent Strassen² reconstruction | 49 | 0 / 4096 | 1000 / 1000 |
| Chen `strassen2-Z2-r49` | 49 | 0 / 4096 | 1000 / 1000 |
| Naive algorithm | 64 | 0 / 4096 | 1000 / 1000 |
| AlphaTensor GF(2) | 47 | 0 / 4096 | 1000 / 1000 |
| Chen C3cyc sample `c3cyc_r49_0000` | 49 | 0 / 4096 | 1000 / 1000 |

The near-miss rank-46 file is **not** valid: 3 unsatisfied Brent equations, 779 / 1000 random products.

## Seeds

Fetched `https://github.com/jeffchen006/tensor-rank-4x4` into `/tmp/seeds/`.
Chen's symmetric GF(2) floors in `agents/sym/data/p2/` contained **1455** schemes, not 1323:

| File | Count | Ranks | Group tag |
|---|---:|---|---|
| `floors-a.jsonl` | 915 | 50, 52, 53 | C3cyc+2cubes |
| `floors-b.jsonl` | 37 | 49 | C3cyc |
| `floors-c.jsonl` | 0 | — | — |
| `floors-d.jsonl` | 371 | 49, 50 | V4tauD2 |
| `floors-d-2red.jsonl` | 66 | 50 | V4tw |
| `floors-d-red2out.jsonl` | 66 | 49 | V4tw |

Also loaded: Strassen², naive 64, six public rank-47 schemes, 40 far rank-48 schemes, and freshly constructed C3 / Z2 random starts.

The C3 action used here is the standard-convention cycle `(U,V,W) ↦ (V, Wᵀ, Uᵀ)`.
Chen V4tauD2 / V4tw seeds are invariant under sandwich by the block-J involution
`P = diag(J2, J2)`. A second independent sandwich involution of that form was not present on those seeds; Klein / block-swap / transpose sectors were still searched.

## Search

`orbit_search` ran 4 threads for 1500 seconds over sectors
`free`, `c3`, `z2pj`, `z2swap`, `z2tau`, `klein`, `s3`.
Moves: equivariant flips, plus-transitions, reductions, residual SA at ranks 46/47/48, drop-and-repair, and ALS when U,V are fixed.

Final checkpoint (`logs/final_checkpoint.txt`):

| Sector | Best exact rank | Best rank-46 Brent HW | Best rank-47 Brent HW | Flips | SA steps |
|---|---:|---:|---:|---:|---:|
| free | 47 | 3 | 0 | 182221020 | 109659699 |
| c3 | 49 | 14 | 18 | 18589010 | 19806044 |
| z2pj | 49 | 48 | 8 | 25697745 | 22417258 |
| z2swap | 49 | 48 | 16 | 26110242 | 22628039 |
| z2tau | 47 | 32 | 0 | 12456991 | 24927139 |
| klein | 49 | 48 | 32 | 17300524 | 10258154 |
| s3 | 49 | 12 | — | 8482956 | 8305202 |

ALS never produced a new exact scheme (`als=0` in every sector).

### Exact schemes recovered

These passed the full verifier. Term-set comparison against the loaded seeds:

| File | Rank | Identification |
|---|---:|---|
| `schemes/best_exact_free_r47.*` | 47 | identical term set to AlphaTensor GF(2) 47 |
| `schemes/best_exact_z2tau_r47.*` | 47 | identical term set to Chen `SYM-Z2-r47-d12a` |
| `schemes/best_exact_c3_r49.*` | 49 | identical to Chen `c3cyc_r49_0000` |

No new rank-47 or rank-48 class was saved. Symmetry-preserving walks from the Chen floors and from Strassen² did not reduce below the seed rank.

### Closest inexact rank-46 candidates

| Sector | Brent HW / 4096 | Valid? |
|---|---:|---|
| free | **3** | no |
| s3 | 12 | no |
| c3 | 14 | no |
| z2tau | 32 | no |
| z2pj / z2swap / klein | 48 | no |

The HW-3 candidate is stored only as a near miss: `schemes/near_miss_free_r46_hw3.*`.
Replacing any one of its 46 terms by a SAT-completed term stayed UNSAT.

## Exact local scans

Rank-1 residual test (delete k terms; if the residual is 0 or one elementary tensor, rank drops):

- Strassen², drop ≤ 4: 231525 combinations, 0 hits of rank ≤ 46
- 8 far rank-48 schemes, drop ≤ 3: 18472 combinations each, 0 hits
- 4 public rank-47 schemes, drop ≤ 2: 1128 combinations each, 0 hits

SAT completion with CaDiCaL: delete two terms of a rank-47 scheme and search one replacement term (1081 pairs each):

| Rank-47 source | Pairs checked | Rank-46 hits |
|---|---:|---:|
| AlphaTensor | 1081 | 0 |
| Kauers–Moosbauer flips | 1081 | 0 |
| SYM d12a | 1081 | 0 |
| IDEA C5 | 1081 | 0 |
| PLinOpt mod-2 | 1081 | 0 |
| PLinOpt mod-2-167 | 1081 | 0 |

All of those 1-term completion instances were UNSAT.

## What this run does and does not show

This run does **not** prove that no rank-46 scheme exists, and it does **not** prove that no symmetric rank-46 scheme exists. It records a 25-minute, 4-core orbit/SA/SAT siege that recovered known rank-47 schemes, stalled at the Chen / Strassen symmetric floors, and left a rank-46 residual of Hamming weight 3.

A later run can restart from `schemes/near_miss_free_r46_hw3.txt` with a longer residual search or a 2-term completion SAT instance.
