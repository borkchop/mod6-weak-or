# `K_4(9,4)` search report

## Problem

`K_4(9,4)` is the smallest quaternary code of length 9 and covering radius 4.
The space has `4^9 = 262144` words. A radius-4 ball has size

```
sum_{k=0}^4 binom(9,k) * 3^k = 12826.
```

The standing upper bound is 64. A linear `[9,3]` code over `GF(4)` realises
that bound. Any code of size 63 is necessarily nonlinear over `GF(4)`,
because linear sizes are powers of 4.

## Verified 64-word covers

Two linear 64-covers were checked by C++ ball-marking and by the Python
auditor.

| Code | Uncovered | Covering radius | Unique-coverage per word | Holes after deleting one word |
|---|---:|---:|---:|---:|
| Published certificate `seeds/linear64.txt` | 0 | 4 | 672 | 672 |
| Matrix-method code `seeds/linear64_lowunique.txt` | 0 | 4 | 166 | 166 |

The second code is the better repair start: its 63-word subsets leave 166
holes, all at distance 5 from the remaining code, and all inside the
radius-4 ball of the deleted word.

Python deletion sensitivity on the low-unique 64-cover: every single-word
deletion leaves uncovered words. The C++ self-test reports the same fact
for the published certificate, with a minimum of 672 holes.

## Best 63-word near-cover

`nearcover_q4_n9_R4_M63_holes166.txt` has 63 distinct words.

- C++ / Python ball-marking: 166 uncovered words
- Exact minimum-distance audit: maximum distance 5, and 166 words at
  distance greater than 4

This is a near-cover, not a covering. It does not improve the upper bound.

## Negative search results

The 166-hole linear 63-subset is a deep local minimum.

- Full 1-opt scan: no relocation of one word reduces the 166 holes.
- Exhaustive distance-1 mutation of every word of every linear 63-subset:
  best remains 166.
- Exhaustive distance-1 2-mutation on eight 63-subsets: best remains 166.
- 3-word exact greedy ruin-and-recreate, 4180 iterations: best remains 166.
- Late-acceptance search from the 166-hole code, 500k steps: best remains 166.

Unrestricted search from other seeds stayed well above 166.

- Exact greedy at `M=63`: 958 holes
- Greedy plus local search: 914 holes
- Random start plus 200k late-acceptance steps: 3597 holes
- 4-thread global search, 480 s, 59 restarts on the logging thread: best 166;
  non-linear restarts ended between 538 and 1466 holes
- Octacode length-9 embeddings, greedy 63-subsets: best 3604 holes
- Random `Z_4`-linear codes of size 64: 0 covers in 5000 trials
- Random `F_2`-additive codes of size 64: 0 covers in 3000 trials
- Random `GF(4)` linear `[9,3]` covers: 45 covers in 2000 trials; best
  unique-coverage 166

CP-SAT on the distance-1 neighbourhood of the low-unique linear code
(1792 candidates) found a 64-word cover in 46 s. The same model with
`M=63` returned `UNKNOWN` after 600 s. The distance-2 neighbourhood
(22528 candidates) exhausted memory.

## Conclusion

This run did not construct a quaternary covering code of length 9, radius 4,
and size 63 or less. The best verified covering remains size 64. The best
verified 63-word code leaves 166 words uncovered.
