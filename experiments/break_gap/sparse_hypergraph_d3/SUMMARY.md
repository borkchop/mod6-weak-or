# Sparse high-rank hypergraph attack at `d = 3`, `N = 28`

Status: computational search, outside Lean. **`d = 3`, `N = 28` was not broken.**
No candidate survived exhaustive verification. The highest independently
verified pairs are the known `d = 3` boundary `N = 27` (symmetric) and a
non-symmetric pair at `N = 26`. Sparse high-rank cubics never produced a
feasible binary partner on the calibration ladder above the pairs already
reachable from matching / symmetric / CEGAR seeds.

A pair is valid when `q` over `F_2` and `b` over `F_3` both have degree at
most `d`, vanish at the origin, and have no common nonzero zero on
`{0,1}^N`. Every claimed witness below was rechecked by the standalone
verifier [`verify.cpp`](verify.cpp) on all `2^N - 1` nonzero inputs.

## Engine

Directory: `experiments/break_gap/sparse_hypergraph_d3/`.

* [`search.cpp`](search.cpp): sparse / Steiner / circulant / dense / pure /
  perturb / matching / symmetric seeds; bit-packed `F_2` RREF on an active
  set of zeros; exact dual certificates (odd-weight subsets of `Z(b)\{0}`
  whose degree-`≤ d` evaluation vectors sum to `0`); simulated annealing
  and dual-guided moves over hyperedge swaps and coefficient flips;
  CEGAR when a sampled system looks feasible; full `2^N` zeta evaluation
  of `b` and `q` before any success is reported.
* [`verify.cpp`](verify.cpp): independent Gray-code sweep that updates
  `(q mod 2, b mod 3)` from the incident monomials, plus a direct
  set-bit re-evaluation on a sample of masks. `N = 28` takes about
  **10.6 s** and visits all `268,435,455` nonzero inputs.
* Self-test (`./search selftest`): zeta vs direct evaluation; matching
  `d = 2`, `N = 10` solvable and `N = 12` matching unsolvable; symmetric
  `d = 3` solvable at `N = 27` and unsolvable at `N = 28`
  (`|Z(b)\{0}| = 80,373,237`, dual weight `1849`, `3.6 s`).

Build and replay:

```
make
./search selftest
./verify witnesses/d3_N26.txt
```

Machine: 4 cores, OpenMP, `g++ -O3 -march=native`.

## Calibration ladder

### Step A — `d = 2`

| N | result | witness | \|Z(b)\\{0}\| | core | independent check |
|--:|:--|:--|--:|--:|:--|
| 10 | **found**, non-symmetric | [`witnesses/d2_N10.txt`](witnesses/d2_N10.txt) | 342 | 1 | 0 / 1,023 |
| 10 | matching seed | [`witnesses/d2_N10_matching.txt`](witnesses/d2_N10_matching.txt) | 270 | 2 | 0 / 1,023 |
| 10 | CEGAR import | [`witnesses/cegar_d2_N10.txt`](witnesses/cegar_d2_N10.txt) | 210 | 6 | 0 / 1,023 |
| 12 | **not found** | near-miss [`witnesses/d2_N12_near.txt`](witnesses/d2_N12_near.txt) | 1,687 | 1 | 7 independent dual obstructions, min dual weight 19 |

Random sparse quadratic `b` at `N = 10` is almost never feasible: 40
random seeds and 30 annealed restarts all failed, typically with 40–150
independent `F_2` obstructions. The matching polynomial is a genuine
non-symmetric pair, and a short feasible walk from it produced the
core-1 witness above. At `N = 12`, 20 matching-family restarts bottomed
out at 3–7 remaining obstructions; the saved near-miss still has a
weight-19 dual certificate. Extension of the `N = 10` witness by one
coordinate also failed (best score left one sampled inconsistency after
90 s).

### Step B — `d = 3`

| N | non-symmetric? | witness | cub / quad / lin | avg deg | flatten rank | core | \|Z(b)\\{0}\| | check |
|--:|:--|:--|:--|--:|--:|--:|--:|:--|
| 16 | yes | [`witnesses/d3_N16.txt`](witnesses/d3_N16.txt) | 557 / 120 / 1 | 104.44 | 16 | 6 | 21,778 | 0 / 65,535 |
| 20 | yes | [`witnesses/d3_N20.txt`](witnesses/d3_N20.txt) | 1,140 / 190 / 0 | 171 | 19 | 18 | 407,210 | 0 / 1,048,575 |
| 24 | yes | [`witnesses/d3_N24.txt`](witnesses/d3_N24.txt) | 2,024 / 276 / 1 | 253 | 24 | 23 | 5,290,300 | 0 / 16,777,215 |
| 26 | yes | [`witnesses/d3_N26.txt`](witnesses/d3_N26.txt) | 2,600 / 325 / 1 | 300 | 25 | 25 | 20,382,466 | 0 / 67,108,863 |
| 27 | symmetric only | [`witnesses/d3_N27_sym.txt`](witnesses/d3_N27_sym.txt) | 2,925 / 351 / 0 | 325 | 27 | 27 | 40,186,618 | 0 / 134,217,727 |

The `N = 16` and `N = 20` non-symmetric pairs come from feasible walks
off the symmetric seed `(e1+e2+e3, 2 e2 + e3)`. The `N = 26` pair is the
CEGAR witness from `origin/codex/gated-cegar-d3`, re-encoded and
rechecked here; `N = 24` is its restriction to the first 24 coordinates.
A 40-step / 76 s walk from the symmetric `N = 27` seed kept **0**
mutations. Extending the `N = 26` witness to `N = 27` failed
(93 slice trials, 181 s).

Highest verified `N` at `d = 3`: **27** (symmetric) and **26**
(non-symmetric). Sparse high-rank annealing did not produce a new pair
at any ladder rung `N ≥ 16`.

### Dual-certificate evolution on random sparse cubics

One uneannealed degree-8 seed per `N`, average hypergraph degree near 8,
flattening rank full, interchangeable core 1:

| N | \|Z(b)\\{0}\| | rank | recorded incons | min dual weight | decide time |
|--:|--:|--:|--:|--:|--:|
| 16 | 21,658 | 696 | 10,167 (full GE) | 59 | 73 s with descent |
| 20 | 349,576 | 1,350 | 56 (CEGAR) | 635 | 3.0 s |
| 24 | 5,594,054 | 2,324 | 63 (CEGAR) | 1,109 | 0.72 s |
| 26 | 22,371,544 | 2,951 | 57 (CEGAR) | 1,425 | 3.2 s |
| 27 | 44,733,817 | 3,303 | 47 (CEGAR) | 1,567 | 5.3 s |
| 28 | 89,477,269 | 3,682 | 59 (CEGAR) | 1,773 | 10.9 s |

`|Z(b)|` sits near `2^N / 3` at every rung. The evaluation matrix on
those zeros has full column rank `M(N)`, and the dual certificates grow
from tens of points at `N = 16` to about `1,770` points at `N = 28`.
The obstruction is global: small-support duals of weight 7–15 appear
on samples, but the full-cube certificates are large.

## Main target: `d = 3`, `N = 28`

**Not broken.** Families searched, each with exact CEGAR / full-cube
checks whenever a 5,000-zero sample looked feasible:

| family | seeds | best sample incons | typical exact CEGAR incons | typical dual | \|Z(b)\\{0}\| |
|:--|--:|--:|--:|--:|--:|
| sparse deg 8 | 4 | 26–171 | 56–68 | 1,773–1,781 | ~89.48e6 |
| sparse deg 6 / 10 / 14 | 3 | 35–84 | 54–63 | 1,751–1,779 | ~89.48e6 |
| Steiner packing | 4 | 0–394 | 51–64 | 1,759–1,781 | ~89.48e6 |
| circulant | 4 | 128–494 | 57–65 | 1,741–1,793 | ~89.47e6 |
| dense | 4 | 353–493 | 53–60 | 1,759–1,793 | ~89.48e6 |
| pure cubic | 4 | 0–1,390 | 55–63 | 93–1,755 | 89.48e6–90.46e6 |
| perturb symmetric | 4 | 0 | 51–70 after re-decide | ~1,780 | ~89.43e6 |

Annealing reduced sampled inconsistency (for example sparse seed 1:
470 → 133 on 5,000 zeros) while the full-cube CEGAR obstruction stayed
near 50–70 independent duals. Steiner seed 1 and several pure/perturb
runs drove the *sample* score to 0; every such candidate failed the
exact full-cube check. One perturb run reported CEGAR `incons = 0`
without a dual; re-deciding it produced `incons = 65`, dual weight
`1,781`, and `verify` counted `89,454,838` violations with `q = 0`.

Extension attempts:

* symmetric `N = 27` seed plus a free 28th slice: 67 trials / 304 s,
  then 49 trials / 181 s, no pair. Best sampled scores were full-rank
  sample-feasible (`≈ -M`) and failed the exact check.
* non-symmetric `N = 26` witness to `N = 27`: failed, as above.

Core cap 12 was active. Every sparse / Steiner / circulant / dense /
pure / perturb candidate that was scored had interchangeable core 1
and flattening rank 28, so the search stayed in the high-rank,
small-core regime requested by the core-scan theorems. That regime
still left `|Z(b)| ≈ 8.95 × 10^7` and a full-rank inconsistent
`F_2` system.

## Where the obstruction hits

1. Sparse high-rank `b` has a pseudorandom zero set of size about
   `2^N / 3`. Covering that set by `{q = 1}` is an overdetermined
   `F_2` system of full rank `M(N)`, and it is inconsistent on every
   probed instance from `N = 16` through `N = 28`.
2. The known successful pairs are scarce and structured: matching at
   `d = 2`, `N = 10`; symmetric cubics through `N = 27`; CEGAR
   perturbations of those seeds. Random coefficient annealing does
   not enter those basins.
3. At `N = 28` the symmetric seed is already impossible, one-vertex
   extensions of the best `N = 26/27` pairs failed, and every
   high-rank family kept a large dual certificate.

No Lean theorem was added. Per the reporting rule, this branch is
pushed without a pull request.

## Logs

* [`logs/campaign.log`](logs/campaign.log) — `d = 2`, `N = 12` restarts,
  `N = 26 → 27` extension, first `N = 28` families.
* [`logs/remaining.log`](logs/remaining.log) — remaining `N = 28`
  families, degree sweep, second extension, `N = 27` walk, `N = 12`
  near-miss.
