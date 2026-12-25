# K_4(8,3) search report

## Outcome

No covering of size `M <= 95` was found. The standing upper bound
`K_4(8,3) <= 96` is therefore unchanged.

The best code produced and independently verified in this run is a
radius-3 covering of `Z_4^8` with **M = 128**. That is weaker than the
1991 bound 96. A second verified covering of size 130 is also stored.

Acceptance criteria for a breakthrough were not met:

- no candidate with `M <= 95` covered all 65,536 words;
- therefore no `witness_M95.txt` (or smaller) was written.

## Problem data

| Quantity | Value |
|---|---|
| Space | `Z_4^8`, size 65,536 |
| Target radius | 3 |
| Ball volume `V_4(8,3)` | 1 + 24 + 252 + 1512 = 1789 |
| Sphere-covering lower bound | `ceil(65536/1789) = 37` |
| Best published lower bound | 46 (Gijswijt–Polak, arXiv:2504.01932) |
| Best published upper bound | 96 (Östergård, 1991; still the table bound) |
| Gap cited in the task | `(96-46)/96 ≈ 52%` |

Kéri's tables list `44–96` for this cell; the lower bound 46 is the later
SDP improvement. Maharaj, arXiv:2610.03760, reports that a search over
`Z_4`-linear codes, additive codes, and unions of their cosets found no
improvement on the 29 open quaternary cells with `n <= 11`. This run
therefore searched non-linear codes, orbit unions, and local search.

## Implementation

All new files live in `covering_codes/k4_8_3/`. Existing mod-6 files were
not modified.

- `verify_covering.py`: independent checker. Method 1 enumerates every
  radius-R ball. Method 2 computes the exact minimum Hamming distance
  from every ambient word to the code. Self-tests include the octacode
  (`M=256`, covering radius 2) and a negative control.
- `src/cover_engine.cpp`: compiled with `-O3 -march=native`. Implements
  Marosi Section 4 focused search (Lemma 3 sphere loss, uncovered-list
  gain, Metropolis/tabu escape) and Section 5 truncated-Yates LNS
  (Proposition 4 exact `g(x)` and sole-coverer loss). Four lanes:
  1. `PSL_2(7)` / subgroup orbit unions, with `S_4` and translation
     symbol actions;
  2. octacode weight-class, puncture, and piecewise-constant seeds;
  3. greedy Yates multi-start, focused search, and Yates LNS with
     step-down `M -> M-1`;
  4. small-orbit unions plus free-word patching and polish.

Hardware: 4 CPU cores. Yates greedy in C++ / NumPy produced an initial
covering near `M = 133–138`.

## Search numbers

Times below are wall-clock seconds on one core unless noted.

| Run | Start | Budget | Best verified cover | Best uncovered at target |
|---|---|---|---|---|
| Lane 3 step-down, seed 2 | greedy cover M=137 | 40 s | M=130 | — |
| Lane 3 step-down, seed 44 | greedy cover M=137 | 180 s | M=132 | — |
| Lane 1 orbit + polish, seed 13 | orbit unions | 180 s | M=134 | — |
| Lane 4 small-orbit hybrid, seed 14 | small orbits | 180 s | M=134 | — |
| Lane 2 octacode seeds, seed 64 | octacode / weight classes | 300 s | M=256 (octacode) | M=96 seed left 1506 uncovered |
| Fixed M=128, seed 52 | greedy M=128, 51 holes | 240 s | **M=128** | 0 |
| Step-down from M=128, seed 61 | verified M=128 | 300 s | M=128 | M=127 left 2 holes, then unrepaired |
| Fixed M=126, seed 62 | partial M=126, 6 holes | 300 s | — | 6 |
| Fixed M=96, seeds 101/102 | greedy, ~830 holes | 300 s | — | 452 / 442 |
| Fixed M=100, seed 103 | greedy, 673 holes | 300 s | — | 304 |
| Fixed M=110, seed 104 | greedy, 324 holes | 300 s | — | 101 |
| `K_4(7,3)` lane 3 | greedy cover ~45–47 | 180–240 s | M=42 | table upper bound is 32 |

The M=128 covering is irredundant: the cheapest single-word deletion
leaves 2 uncovered words. Pair relocation reduced a 2-hole M=127 partial
code to 1 hole; 180 s of further search did not cover the last word
`31002103`.

Direct search at M=96 never approached a covering. After 300 s the best
M=96 state still left 442 words uncovered.

`PSL_2(7)` was generated as the 168 fractional-linear permutations of
`PG(1,7)`. Orbit set-cover restarts produced covers of size about
153–208, then free-word polish reduced one lane-1 run to M=134. That
did not beat the unrestricted lane-3 covers.

The octacode was rebuilt from the generator in Maharaj, arXiv:2610.03760,
and confirmed to have 256 words and covering radius 2. Subsets of size
96 left about 4400–4700 words uncovered at radius 3, similar to a random
code of the same size. Lifting a length-7 covering of size 42 would give
`K_4(8,3) <= 168`, which is worse than both 128 and 96.

## Verification output

Verifier self-test: `SELF-TEST PASSED` (`logs/verify_self_test.txt`).
The octacode negative control deleted each of the 256 words; every
deletion left uncovered words.

Best witness `witness_M128.txt`:

```
n=8 R=3 M=128 space=65536
ball-marking: covered=65536 uncovered=0 time=0.4694s
exact-distance: covered=65536 uncovered=0 covering_radius=3 time=0.2386s
PASS: covering radius 3 <= 3 with M=128
negative-control: deleting each codeword
PASS: negative control; every single-word deletion leaves uncovered words
```

Secondary witness `witness_M130.txt`:

```
n=8 R=3 M=130 space=65536
ball-marking: covered=65536 uncovered=0
exact-distance: covered=65536 uncovered=0 covering_radius=3
PASS: covering radius 3 <= 3 with M=130
PASS: negative control; every single-word deletion leaves uncovered words
```

Length-7 byproduct `candidates/n7_best.txt`:

```
n=7 R=3 M=42 space=16384
ball-marking: covered=16384 uncovered=0
exact-distance: covered=16384 uncovered=0 covering_radius=3
PASS: covering radius 3 <= 3 with M=42
```

Engine self-test (`./cover_engine --self-test`) checked the Yates
transform against brute force, ball volume, octacode radius 2,
`|PSL_2(7)|=168`, and Lemma 3 move deltas.

## Conclusion

This run built the requested verifier and four-lane C++ search, and it
produced independently verified radius-3 coverings of sizes 130 and 128.
It did not reproduce the 1991 code of size 96, and it did not find a
verified covering with `M <= 95`. The claim `K_4(8,3) <= 96` remains the
best upper bound used here.
