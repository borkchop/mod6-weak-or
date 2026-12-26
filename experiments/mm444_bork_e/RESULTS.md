# Lane E results: cold-start descent and unseeded rank-46 ALS

**Outcome: rank 46 was not found.** No file `certs/VERIFIED_RANK_46.*` was written.
The best verified scheme from this lane is the cold-start rank-49 certificate
`certs/best_coldstart.sch`. Cold-start descents did not reach rank 47, so they
produced **0** new rank-47 isomorphism classes beyond the five fingerprints from
PR #232.

Date of run: 2026-12-26. Hardware: 4 Xeon cores, OpenMP. MiniSat was used for
local 8-to-7 / 7-to-6 collapses.

Muse's live update capped the cold-start check and made unseeded rank-46 ALS the
main compute. Both parts were run.

## Cold-start non-basin descent

Independent seeds only: schoolbook 64, Strassen-squared 49, Strassen-squared plus
three splits (52), naive `<4,4,2>+<4,4,2>` (64), and two Strassen `<4,4,2>`
blocks (56). A public rank-26 algorithm for `<4,4,2>` was not assumed, so the
Strassen composition starts at 56 rather than 52. Every trajectory began with a
fresh random `GL(4,2)^3` basis change. AlphaTensor / Chen rank-47 schemes were
never loaded as initializers.

| Quantity | Count |
|---|---:|
| Seconds | 398.7 |
| Cold-start trajectories | 727 |
| Final rank `<= 46` | 0 |
| Final rank 47 | 0 |
| Final rank 48 | 0 |
| Final rank `>= 49` | 727 |
| Best verified rank | 49 |
| New rank-47 isomorphism classes | 0 |

Final-rank histogram: 49:387, 50:17, 51:4, 53:15, 54:10, 55:3, 58:1, 59:2,
60:5, 61:24, 62:97, 63:90, 64:72.

The 387 rank-49 endpoints are Strassen-squared schemes after isotropy, not
rank-47 attractors. Schoolbook and rectangular seeds usually stalled in the
low 60s after a few 8-to-7 drops. No trajectory entered any of the five known
rank-47 classes, and none produced a sixth class.

`certs/best_coldstart.sch` passed `verify_gf2_444.py`.

## Unseeded alternating exact rank-46 factorization

`U,V` were initialized with no rank-47 seed: sparse random, dense random,
schoolbook 46-subsets, punctured Strassen-squared, and an `M_2(F_4)` ansatz.
Each restart solved the sixteen `256 x 46` systems for `W`, then cycled
`W -> U -> V`. A flattening-rank guard rejected collapse toward the zero tensor.

Two ALS runs were made. The first plateaued at residual 16 / nondegenerate 18.
The second enabled repair at residual `<= 24`.

| Quantity | Run 1 | Run 2 | Combined |
|---|---:|---:|---:|
| Seconds | 964 | 1577 | 2541 |
| Restarts | 3564 | 3095 | 6659 |
| Best Brent residual | 16 | 14 | **14** |
| Best nondegenerate residual | 18 | 18 | **18** |
| Repair calls | 0 | 753 | 753 |
| Rank-46 hits | 0 | 0 | 0 |

The residual-14 scheme `certs/plateau_residual14.sch` and the nondegenerate
residual-18 scheme `certs/plateau_nondeg18.sch` are rank-46 near-misses, not
certificates. Independent Python Brent checks match those residuals
(14/4096 and 18/4096). Both plateaus survived:

- exhaustive 1-bit and 2-bit flips,
- residual rank-1 atom replacements,
- 400,000 random 3-bit flips,
- 60 s of additional local walking.

No repair drove a near-miss to 0/4096.

## Verification policy

A rank-`<= 46` candidate would have required exact 4096-entry GF(2) Brent
verification and 10,000 random products. No such candidate appeared.

## Artifacts

- `logs/coldstart_summary.json`, `logs/als_summary.json`
- `certs/best_coldstart.sch` — verified rank 49
- `certs/plateau_residual14.sch` — rank-46 residual 14
- `certs/plateau_nondeg18.sch` — nondegenerate rank-46 residual 18
- `fingerprints/known5.txt` — the five PR #232 class labels
