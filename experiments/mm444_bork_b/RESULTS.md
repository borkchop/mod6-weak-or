# Lane B results: higher-order multi-way collapse `47/48/49 -> 46`

Target: an exact bilinear scheme of rank `<= 46` for `<4,4,4>` over GF(2).
Published upper bound at the start of this run: **47**.

## Outcome

**No rank `<= 46` scheme was found.** The best independently verified rank remains **47**.

The retained best scheme is `certificates/best_rank47.sch`. `verify_gf2_444.py` reports:

- Brent residual `0/4096`
- `10000/10000` random 4×4 GF(2) matrix products
- exact rank 47

No `HIT_RANK_LE_46` file and no rank-`<= 46` certificate were written.

## Seeds

`load_seeds.py` collected Brent-valid schemes from PRs #226, #227 and #228, then deduplicated them.

| Pool | Unique valid schemes |
|---|---:|
| Rank 47 | 75 |
| Rank 48 | 240 |
| Rank 49 | 77 |
| Other | 1 |

Rejected or invalid inputs: 8. Manifest: `seeds/MANIFEST.txt`.

## Collapse counts

A tuple is counted as tested when the corresponding collapser is invoked. A trigger is a replacement that strictly lowers the scheme rank and still satisfies Brent. Flattening rank and slice rank are necessary screens; every survivor is given an exact GF(2) rank decision on the restricted tensor.

### Combined totals, both runs

| Collapse | Tested | Triggered |
|---|---:|---:|
| `4-to-3` | 540,251,766 | 47 |
| `5-to-4` | 4,447,662,919 | 21 |
| `5-to-3` | 4,447,662,919 | 0 |
| `6-to-4` | 4,470,774,900 | 0 |
| `6-to-3` | 1,882,231,807 | 0 |
| `7-to-4` | 1,620,000 | 0 |
| `3-to-2` | 78,076,688 | 2,780 |

Exact rank calls after the flattening screen: 68,006.

### Exhaustive seed scans

The first run scanned every loaded rank-47, rank-48 and rank-49 seed before walking.

| Pool | `4-to-3` tested | `5-to-4` / `5-to-3` tested | `6-to-4` tested | Rank drops logged |
|---|---:|---:|---:|---|
| 75 rank-47 schemes | 13,377,375 | 115,045,425 each | 805,317,975 | none; every scheme stayed at 47 |
| 240 rank-48 schemes | exhaustive | exhaustive | exhaustive | 233 schemes dropped `48 -> 47` |
| 77 rank-49 schemes | exhaustive | exhaustive | exhaustive `6`; sampled `7-to-4` | no logged drop below the input rank during that phase |

On the rank-47 pool the exhaustive `4/5/6` counts match `75 * C(47,k)` exactly, and none of those collapses triggered. The later triggers all occurred on rank-48 schemes or on plus/flip images, and they stopped at rank 47.

## Walks

Two timed runs used 4 OpenMP threads.

| Run | Wall time | What ran | Best rank |
|---|---:|---|---:|
| Scan + first walk | 3600.0 s | exhaustive scans, then plus walks | 47 |
| Repaired walk | 1200.0 s | `47 -> 48 -> 49` plus, flips, then exact collapsers | 47 |

The first walk recorded 1,250 plus-transitions and 0 flips: the catalogue rank-47 schemes are flip-free, and an immediate reduction undid the plus images before a flip could fire. The follow-up walk kept the rank-48/49 images, biased moves by the sampled minimum of `dim(U_S)+dim(V_S)+dim(W_S)` on 4/5/6-subsets, and then fired the collapsers.

Follow-up walk counters: 7,292 walk steps, 4,918 plus-transitions, 2,566 flips, 613 splits, 540 isotropy moves. Combined with the first run: 9,111 walk steps, 6,168 plus-transitions, 2,566 flips.

During the follow-up walk, `4-to-3` triggered 32 times and `5-to-4` triggered 7 times. `5-to-3`, `6-to-4`, `6-to-3` and `7-to-4` did not trigger. Best rank stayed 47.

## Search limits

This is a search report, not a lower-bound proof.

- Rank-47 and rank-48 `4/5/6` scans were exhaustive. Rank-49 `7-to-4` was sampled at 20,000 tuples per seed.
- Walk `6-to-4` checks were sampled, 400 tuples per collapse probe, after the exhaustive seed scans.
- The first 3600 s walk did not exercise flips; the extra 1200 s walk did.
- Hardware: 4 CPU cores.

The current verified upper bound from this lane is **47**.
