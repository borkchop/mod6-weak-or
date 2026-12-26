# Results: GF(2) `<4,4,4>` plus-transition flip-graph siege

**Outcome: rank 46 was not found.** The best verified scheme in this lane has rank 47, matching the 2022 record of AlphaTensor and Kauers–Moosbauer. No claim of a new world record is made.

## Target

Find an exact bilinear scheme for 4×4 matrix multiplication over `F_2` with rank `<= 46`. Current published upper bound: 47.

## What was built

- Independent exact verifier `verify_gf2_444.py`: all 4,096 Brent equations over GF(2), 1,000 random 4×4 products, and exact nonzero rank.
- Compact seeds parsed from reachable public sources, plus Strassen² generated in code.
- C++20 / AVX2 / OpenMP engine `flip_plus_siege.cpp` with bit-packed flips, bucket reductions, Arai plus-transitions, term splits, canceling-pair insertions, and random `GL_4(F_2)^3` sandwich / transpose / cycle restarts.

Self-test: Strassen² rank 49 satisfies Brent; flips, plus-transitions, splits, reductions, and isotropy preserve Brent.

## Seeds

All four requested repositories were reachable and cloned into `/tmp/seeds/` (not committed).

| Source | Status |
|---|---|
| `jeffchen006/tensor-rank-4x4` | cloned; C1–C5, far rank-47, 240 rank-48 schemes |
| `jakobmoosbauer/flips` `solutions/444-47-mod2.exp` | cloned and verified |
| `google-deepmind/alphatensor` `factorizations_f2.npz["4,4,4"]` | cloned and verified |
| `big-brain-zaru/FastMatrixF2` `gamma47_B_rank47.json` | cloned and verified |
| Strassen² | generated in Python and C++; verified rank 49 |

Verified compact seed counts: 9 rank-47, 240 rank-48, 2 rank-49 (generated Strassen² and Chen’s Strassen²). Every seed passed `verify_gf2_444.py`.

Observed seed facts, recomputed here:

- Every stored rank-47 representative used here is flip-free: 0 shared-factor pairs.
- Strassen² over GF(2) is also flip-free (49 unique factors on each axis).
- All 240 sampled Chen rank-48 schemes have at least one shared-factor pair, and none has an immediate two-factor reduction.

A 40 s walk from the rank-48 pool recovered a verified rank-47 scheme whose canonical factor-rank histogram matches AlphaTensor’s C1 class. A 50 s walk from Strassen² / naive 64 did not descend below rank 49.

## Main siege

Command:

```bash
OMP_NUM_THREADS=4 ./flip_plus_siege --seconds 1320 --seed-dir seeds --out logs
```

Hardware: 4 CPU cores. Wall time: **1320.0 s**.

| Quantity | Value |
|---|---|
| Best rank | **47** |
| Rank `<= 46` hit | no |
| Independent verification of `best_final.json` | VALID, rank 47, 4096 Brent equations, 1000/1000 products |
| Flips | 561,327,249 |
| Mean flips/sec | 425,248 |
| Plus-transitions / splits attempted | 196,549,275 |
| Rank-reducing rewrites counted | 164,329,261 |
| Isotropy restarts | 48,517 at t=1260.7 s |
| Internal Brent failures | 0 |
| Distinct rank-47 scheme hashes | 50,480 |
| Distinct rank-47 signatures logged by the engine | 18 |

The 50,480 hashes are **not** 50,480 inequivalent classes. Most are isotropy images of schemes already at rank 47. The engine signature is also not a complete `GL_4(F_2)^3 × S_3` invariant.

Checkpoints were written every 60 s to `logs/checkpoints.log` and `logs/siege.stdout`. Best rank stayed 47 from the first checkpoint through the final line.

## Rank-47 class comparison

The engine dumped the first 64 distinct rank-47 hashes. All 64 verified. Canonical factor-rank histograms:

| Matching known class | Count among 64 dumps |
|---|---|
| C1 AlphaTensor | 47 |
| C2 Kauers–Moosbauer | 10 |
| C3 plinopt mod 2 / γ47B histogram | 4 |
| C4 SYM d12a | 3 |
| C5 flip-free | 0 |
| Novel histogram | 0 |

C5 did not appear in that 64-scheme dump. That dump is a prefix of discovered hashes, not a complete census.

The saved best scheme `best_rank47.json` has the C1 histogram and is flip-free (flip-graph degree 0). Its naive `{0,1}` embedding does not satisfy the Brent equations over `Z` (3,061 wrong equations). The first Hensel system for a `Z/4Z` lift of that embedding is inconsistent (rank 2117, 2256 unknowns, 264 inconsistent rows). That matches the known obstruction pattern for characteristic-2 rank-47 schemes; it is not a lift.

## C5-escape follow-up

A separate 180 s, 4-thread run started from C5 (plus the engine’s generated Strassen² and naive-64 seeds):

- best rank 47, verified
- 80,702,715 flips, 5,958,865 plus-transitions, 0 Brent failures
- all 64 dumped rank-47 schemes kept the C5 canonical histogram
- no rank 46

In this short follow-up, plus-transitions from C5 returned to the C5 histogram class. That is evidence about this walk, not a proof that C5 is isolated under every plus-transition.

## Negative result

This lane did **not** produce a verified rank-46 scheme. The DeepMind / Kauers–Moosbauer rank-47 record for `<4,4,4>` over GF(2) stands after this search.

Files:

- `logs/siege.stdout`, `logs/checkpoints.log`: 60 s checkpoints and final counters
- `best_rank47.json`: verified rank-47 witness from the main siege
- `logs/rank47_discovered.jsonl`: 64 verified rank-47 dumps
- `logs/c5_escape.stdout`: C5 follow-up counters
