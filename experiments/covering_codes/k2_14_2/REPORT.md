# \(K_2(14,2)\) search report

## Outcome

The published upper bound \(K_2(14,2)\le 248\) (Bertolo–Di Pasquale–Santisi,
2006) was **not improved**. No covering of size \(M\le 247\) was found, so no
Leaps in Bounds YAML certificate was written.

| Item | Value |
|---|---|
| Target | \(M\le 247\), radius \(R=2\), length \(n=14\) |
| Literature lower bound | 170 |
| Literature upper bound | 248 |
| Best covering verified here | 248 words, 0 holes |
| Best near-cover | **247 words, 30 holes**, covering radius 3 |
| YAML certificate | not written |

## Independent verification

Two checkers that do not share code:

1. `verify_bfs.cpp` — BFS on the 14-cube
2. `verify.py` — exhaustive Hamming distances

Both report the same distance histograms.

**248-word seed** (union of 62 cosets of a \([14,2,3]\) code; syndromes from
the 2026 ProofXiv reconstruction of a normal 248-word code):

- size 248
- covering radius 2
- uncovered 0
- histogram: 248 / 3296 / 12840 at distances 0 / 1 / 2
- both checkers: PASS

**247-word near-cover** (drop the least-unique word of that seed):

- size 247
- covering radius 3
- uncovered **30**
- histogram: 247 / 3285 / 12822 / 30 at distances 0 / 1 / 2 / 3
- both checkers: FAIL as a covering, agreeing on 30 holes

## Why 247 is a different problem from 248

Any union of cosets of a linear code of dimension \(\ge 1\) has even size.
A 247-word code therefore cannot come from the matrix method. The search
used unrestricted SA/LNS plus even-size matrix searches for \(M\le 246\).

The 248-word seed is locally rigid:

- every codeword uniquely covers at least 30 words
- deleting one word leaves 30–61 holes
- no other single word covers those 30 holes
- exhaustive 2-for-1 switches: 30628 pairs, none repairable by one added word
- sampled and low-unique 3-for-2 switches: no exact 2-word repair
- CP-SAT LNS freeing 4–20 centers around the 30 holes: INFEASIBLE
- freeing 24–32 nearest centers: UNKNOWN after 70s each
- 30 iterated kicks of 4–12 words, each followed by 4s SA: always returned to 30 holes

Direct-sum Hamming \(H_7\oplus H_7\) has 256 words and 12800 uniquely covered
words. Dropping one word leaves 50 holes that 90s SA did not repair.

## Search log (exact)

Unrestricted, \(M=247\):

| Start | Initial holes | Best holes | Notes |
|---|---|---|---|
| deterministic greedy | 261 | 252 | 180s SA/LNS |
| randomized greedy restarts | ~700+ | 716 | 20×10s |
| random 247 words | ~3300 | 695 | 240s |
| Hamming DS shrunk to 247 | 450 | 396 | 15s |
| twisted Hamming shrunk | 342 | 325 | 15s |
| shortened Hamming shrunk | 2801 | 756 | 10s |
| 248-seed minus 1 | 30 | **30** | SA, ILS, CP-SAT LNS |

Matrix method (even sizes):

| \(k\) | \(\lvert S\rvert\) | code size | best syndrome holes |
|---|---|---|---|
| 12 known columns | 62 | 248 | 0 (rediscovered covering) |
| 12 known columns | 61 | 244 | CP-SAT UNKNOWN at 180s; drop-one LS stuck at 36 |
| 12 known, greedy+SA | 62 | 248 | 66 after 40s; 85 after 180s |
| 10 | 16 | 256 | covering found |
| 10 | 15 | 240 | 19 |
| 11 | 31 | 248 | 106 after 15s |
| 11 | 30 | 240 | 100 after 8s |
| 9 | 8 | 256 | covering found |
| 9 | 7 | 224 | CP-SAT UNKNOWN / SA 20 holes |
| 8 | 3 | 192 | some column tuples INFEASIBLE, others UNKNOWN |

Full unrestricted CP-SAT/SAT for \(M=247\) or \(248\) did not finish: the
sequential-counter encoding has about \(8\cdot 10^6\) clauses.

## Algebraic seeds checked

- Hamming direct sum \(H_7\oplus H_7\): 256 words, covering radius 2
- Twisted 7+7 Hamming maps with twists 1, 3, 7, 15: 256 words, radius 2
- Shortened Hamming \([14,10]\): 1024 words, radius 2
- 248-word coset union: radius 2

None of the 256-word seeds survived decremental repair to 255.

## Files

- `data/artifacts/seed_248.txt` — verified 248-word covering
- `data/artifacts/near_cover_247_holes30.txt` — best 247-word near-cover
- `data/artifacts/near_cover_247_holes252.txt` — best unrestricted SA code from greedy
- `data/artifacts/verify_*.txt` — checker transcripts
