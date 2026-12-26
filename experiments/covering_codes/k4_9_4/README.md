# Search for `K_4(9,4) <= 63`

Target: a quaternary covering code of length 9 and radius 4 with at most 63 words.
The published upper bound is `K_4(9,4) <= 64` (Östergård 1991). The current
Leaps in Bounds certificate for 64 is a linear `[9,3]` code over `GF(4)`.
The sphere-covering bound is 21; the literature lower bound is 27.

This directory contains the search engine, independent verifiers, seeds, and
the best near-covers found in this run.

## Result of this run

No covering with `M <= 63` was found. The bound `K_4(9,4) <= 64` is unchanged.

The best independently checked 63-word code is
`nearcover_q4_n9_R4_M63_holes166.txt`: 63 distinct words, covering radius 5,
exactly **166** words of `Z_4^9` left uncovered at radius 4.

That near-cover is a 63-word subset of a linear `[9,3]_4` covering whose
codewords have unique-coverage 166. Deleting one word from the published
64-word certificate leaves 672 holes. A matrix-method search found other
linear 64-covers with unique-coverage 166, which is the best linear value
seen in this run.

## Layout

| Path | Role |
|---|---|
| `src/cover_engine.cpp` | C++ ball-marking engine, self-test, and local search |
| `verify.py` | Independent Python audit: ball marking, exact distances, BFS radius, deletion sensitivity |
| `seeds/linear64.txt` | Published 64-word certificate, rewritten one word per line |
| `seeds/linear64_lowunique.txt` | Linear 64-cover with unique-coverage 166 per word |
| `nearcover_q4_n9_R4_M63_holes166.txt` | Best 63-word near-cover |
| `REPORT.md` | Methods, numbers, and negative results |

## Build and check

```bash
make -C experiments/covering_codes/k4_9_4 engine
cd experiments/covering_codes/k4_9_4
./cover_engine --self-test
python3 verify.py --self-test
./cover_engine --verify seeds/linear64_lowunique.txt
python3 verify.py seeds/linear64_lowunique.txt --expect-m 64 --negative-control
```

A claimed covering is accepted only after:

1. C++ ball-marking reports 0 uncovered words
2. Python exact distance / BFS reports covering radius `<= 4` and size `M`
3. Every single-word deletion leaves at least one uncovered word

## Search methods tried

- Delete-one repair from both the published 64-word code (672 holes) and the
  low-unique linear 64-cover (166 holes)
- Exact greedy, random restarts, late-acceptance local search, simulated
  annealing, and 3-word ruin-and-recreate
- Exhaustive distance-1 mutations of every linear 63-subset, and exhaustive
  distance-1 2-mutations of eight 63-subsets
- CP-SAT set cover in the distance-1 Hamming neighbourhood of the linear
  64-cover (1792 candidates). `M=64` is feasible; `M=63` was `UNKNOWN` after
  600 s
- Octacode embeddings of length 9, then greedy 63-subsets
- Random `Z_4`-linear and `F_2`-additive codes of size 64

None of these produced a verified covering of size 63 or less.
