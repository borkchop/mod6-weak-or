# ⟨2,5,5⟩ search summary

Date: 2026-12-26. Machine: 4 CPU cores.

## Verification of the Hopcroft–Kerr seed

Both independent exact checkers accepted the published rank-40 scheme with
discrepancy 0 on all 2,500 Brent equations over `Z`:

- `verify_python.py schemes/hopcroft_kerr_40.yml`
- `verify_cpp schemes/hopcroft_kerr_40.yml`

See `verify_hk_python.json` and `verify_hk_cpp.json`.

The Hopcroft–Kerr scheme is isolated on the GF(2) flip graph: all 40 factor
triples are distinct, so it has no flip neighbours until a plus-transition or
split is applied.

## Search outcome

**Rank 39 was not reached** over GF(2), GF(3), or `Z`. No candidate scheme of
rank ≤ 39 was emitted, so Hensel lifting was not invoked on a new scheme, and
no `matmul-rank-2-5-5-upper-39.yml` certificate was written.

The standing verified upper bound remains 40.

## Wave statistics

| Wave | Duration | Threads | Seeds | Best F2 | Best F3 | Best Z | F2 steps | F3 steps | Z steps | Plus | Hits |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2400 s | 4 | HK-40 + naive-50 | 40 | 40 | 40 | 189,222,188 | 74,123,823 | 176,509,909 | 5,027,412 | 0 |
| 2 | ~35 s (stopped) | 4 | HK-40 + naive-50 | 40 | 40 | 40 | ~0.68 M | ~1.18 M | ~2.89 M | ~0.62 M | 0 |
| 3 | 1200 s | 4 | HK-40 + naive-50 | 40 | 40 | 40 | 14,808,974 | 39,569,800 | 92,546,345 | 34,884 | 0 |

Wave 1 used immediate reduction after every plus, which collapsed
`40 → 41 → 40` before the higher-rank scheme could walk. Wave 2 confirmed that
pathology (`plus ≈ reductions ≈ steps`) and was stopped. Wave 3 walks for
hundreds of steps at rank 41/42 before accepting a reduction below the
pre-plus rank.

Wave 1 F2 reductions (1,976,693) are almost entirely plus-collapses back to
rank 40. Wave 3 F2 reductions (34,877) track the plus count (34,884) for the
same reason: after the exploration window the walk typically returns to a
rank-40 scheme, never to rank 39.

## Operators used

- GF(2) bit-parallel flips, pairwise / 3-term / full dependence reductions
- Plus-transitions `40 → 41 → 39` and `40 → 41 → 42 → 39`
- Random `GL(2,2) × GL(5,2) × GL(5,2)` isotropies
- `Z_5` / `D_5` and `5 = 2+3` block-permutation biased walks
- GF(3) flip/plus lane and a small-coefficient `Z` lane

A separate GF(2) probe from the naive rank-50 scheme found no reduction in
5·10^5 steps with full dependence checks, so descending from the standard
algorithm on this format is slower than the 2×2×2 sanity check, which
recovered Strassen rank 7 in 198/200 short trials.
