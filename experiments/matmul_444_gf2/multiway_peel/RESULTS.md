# Lane C results: multi-way collapse and subspace peeling

Target: an exact bilinear scheme of rank `<= 46` for `<4,4,4>` over GF(2).
Published upper bound at the start of this run: **47**.

## Outcome

**No rank `<= 46` scheme was found.** The best verified rank remains **47**.

Every retained scheme below was checked by `verify_gf2_444.py`:

- all 4096 Brent equations over GF(2)
- 1000 random 4×4 matrix products against schoolbook multiplication
- exact nonzero term count

| Scheme | Rank | Brent | Random products | Verifier |
|---|---:|---|---|---|
| AlphaTensor `factorizations_f2.npz` | 47 | 4096/4096 | 1000/1000 | VALID |
| Kauers–Moosbauer `444-47-mod2.exp` | 47 | 4096/4096 | 1000/1000 | VALID |
| Chen C5 `IDEA-Z2-r47-tworeduce-novel445.json` | 47 | 4096/4096 | 1000/1000 | VALID |
| Strassen² generated in `load_seeds.py` | 49 | 4096/4096 | 1000/1000 | VALID |
| Multi-way engine best | 47 | 4096/4096 | 1000/1000 | VALID |
| Peel engine best | 47 | 4096/4096 | 1000/1000 | VALID |
| Chen rank-48 sample `r48_0000` before collapse | 48 | 4096/4096 | 1000/1000 | VALID |
| Same scheme after multi-way collapse | 47 | 4096/4096 | 1000/1000 | VALID |

No file `VERIFIED_RANK_46_GF2.json` was written, because no candidate of rank `<= 46` survived the Brent check.

## What the engines actually did

### Engine 1 — `multiway_collapse`

The engine searches subsets of size 3..6, builds the local span tensor, and tries to replace the subset by a shorter decomposition. It also applies equal-factor cluster rank reductions, flips, 2→3 expansions, same-rank rewrites, and the verified isotropy

```
U' = X U Y,   V' = Y^{-1} V Z,   W' = X^{-T} W Z^{-T}.
```

Pairwise `full_reduce` alone did **not** drop any of the first 200 sampled Chen rank-48 schemes. The multi-way scan did:

| Scan | Rank-48 schemes scanned | Collapsed 48 → 47 | Collapsed below 47 |
|---|---:|---:|---:|
| First multi-way scan | 600 | 464 | 0 |
| Restarted multi-way scan | 600 | 464 | 0 |

The witness `witnesses/r48_0000_collapsed_r47.sch` is a verified rank-47 scheme obtained from a verified rank-48 seed that pairwise reduction left at rank 48. So the higher-order collapse is real, and on this sample it reaches the known rank-47 ceiling without crossing it.

Restarted walk, 960.3 s, 2 threads:

| Counter | Value |
|---|---:|
| Seeds scanned | 676 |
| Walk steps | 11289 |
| Successful collapses during the walk | 13 |
| Same-rank rewrites | 12 |
| 2→3 expansions | 1271 |
| Flips | 5 |
| Isotropy moves | 1125 |
| Best rank | 47 |

The first multi-way process scanned the same seed set, checkpointed through the scan, and was then restarted so the walk phase would checkpoint every 60 seconds. Its scan also recorded 464 drops of the form 48 → 47.

### Engine 2 — `peel_siege`

The peeler kills an A-coordinate, A-row, A-column, two-row set, or a sparse A-mask with `p` rank-1 terms, then reduces the residual. A successful peel reconstructs a full `<4,4,4>` scheme from the peel terms plus the residual decomposition.

| Run | Wall time | Peel trials | Constraints killed | Best total rank | Best `<3,4,4>` rank |
|---|---:|---:|---:|---:|---:|
| First peel process | checkpointed through 360.5 s, then stopped without a completion line | 4773 at last checkpoint | 2955 | 47 | not yet searched |
| Resumed peel process | 960 s | 5977 peel trials, then 60,376,587 `<3,4,4>` walk trials | 5977 | 47 | 38 |

The `<3,4,4>` walk started from the verified AlphaTensor rank-38 seed. It did not find rank 37. The published upper bound used here remains 38; this run does not claim a new `<3,4,4>` record.

A typical successful peel in this implementation used `p = 4` and a residual whose U-flattening rank was 15. After reduction the reconstructed full scheme had rank 47, matching the input record and not improving it.

## Seeds

`load_seeds.py` verified and converted:

- Strassen² rank 49, generated directly in code
- schoolbook rank 64
- AlphaTensor rank 47
- Moosbauer rank 47, after converting the `.exp` C-factor from transposed index order to the standard convention
- Chen C5, C4, AT47, KM47, two PLinOpt rank-47 schemes, Chen Strassen², and three far rank-47 schemes
- 600 sampled Chen GF(2) rank-48 schemes, 12 of them spot-checked VALID
- 60 symmetric Chen schemes
- AlphaTensor `<3,4,4>` rank 38 and `<2,4,4>` rank 26, stored under `seeds/rect/`

Source copies were also placed in `/tmp/seeds/`.

## Search limits

This was a 4-core CPU run. The multi-way scan covered 600 rank-48 schemes, not the full Chen catalogue. Subset collapses of size 5 and 6 were sampled, and exact local rank search was capped by a node budget. The peel search used randomized spill after a structured projection decomposition. These limits mean the negative result is a search report, not a proof that rank 46 is impossible.

The current verified upper bound from this lane is **47**.
