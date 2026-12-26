# `K_4(8,3)` search report

## Outcome

No covering of size `M <= 95` was found. The standing upper bound
`K_4(8,3) <= 96` is unchanged, so no Leaps in Bounds YAML certificate was written.

The published 96-word covering from Kéri's tables was reconstructed as a seed and
independently verified. Deleting any one of its words leaves 183 to 216 holes.
The best 95-word near-cover in this run is that deletion:

- file: `nearcover_M95_holes183.txt`
- `M = 95`
- uncovered words at radius 3: **183**
- covering radius: **4**

Both independent checkers agree on those numbers.

## Problem data

| Quantity | Value |
|---|---|
| Space | `{0,1,2,3}^8`, size 65,536 |
| Target radius | 3 |
| Ball volume | 1 + 24 + 252 + 1512 = 1789 |
| Sphere-covering lower bound | `ceil(65536/1789) = 37` |
| Best published lower bound | 46 |
| Best published upper bound | 96 (Östergård, 1991) |

## Verification of the 96-word seed

`seeds/keri96.txt` is the explicit covering listed at
`https://old.sztaki.hu/~keri/codes-hu/lemez/General/K4_8_3.txt`.
It is a search seed, not a new bound.

C++ checker:

```
n=8 q=4 R=3 M=96 space=65536
ball-marking: uncovered=0
bfs: uncovered=0 covering_radius=3
PASS: covering radius 3 <= 3 with M=96
PASS: negative control; every single-word deletion leaves uncovered words
```

Python checker:

```
n=8 q=4 R=3 M=96 space=65536
exact-hamming: uncovered=0 covering_radius=3
bfs: uncovered=0 covering_radius=3
PASS: covering radius 3 <= 3 with M=96
PASS: negative control; every single-word deletion leaves uncovered words
```

The 96 words form 22 length-3 prefixes and 16 length-4 suffixes. Twenty prefixes
carry 4 words and two prefixes carry 8 words.

## Best 95-word near-cover

C++:

```
M=95
ball-marking: uncovered=183
bfs: uncovered=183 covering_radius=4
```

Python:

```
M=95
exact-hamming: uncovered=183 covering_radius=4
bfs: uncovered=183 covering_radius=4
```

Only the deleted 96th word covers all 183 holes. Exhaustive 1-opt from a
192-hole deletion returns to a 183-hole 95-subset of the same 96-cover and then
stalls.

## Search log

| Run | Start | Budget | Best uncovered at M=95 |
|---|---|---|---|
| Delete one word from the 96-cover | 96-cover | exact | 183 to 216 |
| Exhaustive 1-opt | 192-hole deletion | full scan | 183 |
| Late-acceptance SA | 183-hole near-cover | 90 s, 765k steps | 183 |
| Hot SA with kicks | 183-hole near-cover | 120 s | 183 |
| 1-opt / 2-opt / LNS repair | 183-hole near-cover | 120 s | 183 |
| CP-SAT switching, k=3,4,6,8 | 183-hole near-cover | 25 s each | infeasible or 183 |
| CP-SAT switching, k=8,10,12 | 183-hole near-cover | 40 s each | UNKNOWN, best 183 |
| Structured palette, 1408 words | prefixes × suffixes | CP-SAT 600 s | UNKNOWN for exact M=95 |
| Same palette, minimise holes | 95 words | 120 s | 183 |
| Distance-1 palette, 2240 words | 96-cover ball | 180 s | UNKNOWN exact; min holes 183 |
| Palette local search | 1408-word palette | 120 s | 183 |
| Palette set cover | 1408-word palette | 60 s | incumbent 96, no 95 |
| Unrestricted SA | random 95 words | 90 s | 1617 |
| Scratch greedy/SA | unrestricted | 8 s | 722 at M=95; 665 at M=96 |
| Length-7 lift | `K_4(7,3)=32` | exact | 4-lift gives M=128, radius 3 |

`Z_4`-linear / additive coset seeds were generated only as warm starts. The
octacode self-test confirmed 256 words and covering radius 2. Those linear
families were not the source of the 183-hole near-cover.

## Conclusion

This run independently verified the published covering `K_4(8,3) <= 96` and
searched for a 95-word covering by deletion repair, SA/LNS, palette CP-SAT, and
unrestricted local search. The best verified 95-word code leaves 183 words
uncovered. No YAML certificate was written.
