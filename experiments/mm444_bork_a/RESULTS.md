# Lane A results: rank-47 basin harvest for `<4,4,4>` over GF(2)

**Outcome: rank 46 was not found.** The best verified scheme remains rank 47. No file `certs/VERIFIED_RANK_46.*` was written, because no candidate of rank `<= 46` survived the exact Brent check.

Date of run: 2026-12-26. Hardware: 4 Xeon cores, OpenMP.

## Independent verification

- C++ `verify_pool`: `pool/rank47_pool.jsonl` checked 117056 schemes, `bad=0`, `rank_ne_47=0`, `best_rank=47`.
- C++ `verify_pool`: `pool/rank47_lowweight.jsonl` checked 98215 schemes, `bad=0`.
- Python `verify_gf2_444.py --products 1000 certs/best_rank47.sch`: VALID, rank 47.
- Python Brent plus 200 random products on 40 pool schemes, including weight-1 deletions: 0 failures.

A rank-46 certificate would have required 0/4096 Brent residual and 10,000 random products. No such candidate appeared.

## Seeds

Loaded from PRs #226, #227, #228 and Chen's public catalogue, then Brent-checked:

| Rank | Verified seeds |
|---|---:|
| 47 | 76 |
| 48 | 8797 |
| 49..64 | 1339 |

The 76 rank-47 seeds fall into **5** `GL(4,2)^3 / S_3` neighbor-rank classes.

## Search

1. First harvest: 1200 s, 4 threads, 86864 basin hops, plus multi-way collapse of the rank-48/higher seeds. Pool reached 74557 verified rank-47 schemes. Best rank 47.
2. Diversity follow-up: resumed that pool, ran a 3-path class hunt over all rank-48 seeds and a 2-path hunt over higher-rank seeds, then 600 s of deeper plus kicks (`47 -> 49..53`), flips, `GL(4,2)^3 / S_3` jumps, same-rank rewrites, and multi-way collapse. Class hunt collapsed 20602 paths back to rank 47. Follow-up hops: 31974. Discarded Brent failures: 39. None of those failures were retained.

Local 3-to-2 / 4-to-3 / 5-to-4 repair ran around weight-1 and weight-2 deletions. No repair dropped the rank below 47.

## Harvest

| Quantity | Count |
|---|---:|
| Verified rank-47 schemes in the pool | 117056 |
| Distinct term-sets not equal to an input rank-47 seed | 117052 |
| Neighbor-rank isomorphism classes in the pool | 5 |
| New isomorphism classes beyond the seeds | 0 |
| Schemes with a weight-1 single-term deletion | 33455 |
| Schemes with a weight-2 single-term deletion | 40283 |
| Schemes with a weight-3 single-term deletion | 21548 |
| Schemes whose best single-term deletion has weight 1 / 2 / 3 | 33455 / 40002 / 11995 |
| Schemes with a 2-term deletion of residual weight `<= 4` | 7166 |
| Schemes with subset span score `<= 18` | 49235 |
| Best single-term deletion weight | 1 |
| Best 2-term deletion weight | 3 |
| Best sampled span score | 17 |

Class sizes: 37724, 33437, 15308, 15302, 15285.

The pool is large and rich in low-weight deletions, which is the SAT large-neighborhood input this lane was asked to feed. Under the neighbor-rank invariant, every harvested scheme is isomorphic to one of the five classes already present in the 76 rank-47 seeds. The class hunt and the deeper hops did not produce a sixth class.

## Artifacts

- `pool/rank47_pool.jsonl.gz` — full verified pool
- `pool/rank47_lowweight.jsonl.gz` — schemes with a weight-`<= 3` deletion, a 2-deletion of weight `<= 4`, or span score `<= 18`
- `certs/best_rank47.sch` — verified rank-47 certificate
- `summary.json` — machine-readable counts
