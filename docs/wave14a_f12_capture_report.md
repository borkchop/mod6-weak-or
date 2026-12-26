# Wave 14A: multi-column search for `f_12(12) < 34`

**No new record.** The verified upper bounds from Wave 13B still stand, and this wave did not produce a shorter generator.

| `N` | verified length | rank | bad words | construction |
|---:|---:|---:|---:|---|
| 12 | **34** | 12 | 0 | `I_7` direct sum with `S_5` punctured at `{1,2,3,8}` |
| 13 | **57** | 13 | 0 | punctured `I_3 ⊕ MacDonald(5,2) ⊕ MacDonald(5,2)` |
| 14 | **124** | 14 | 0 | `I_2 ⊕ MacDonald(6,1) ⊕ MacDonald(6,2)` |

So the verified inequalities remain

`f_12(12) ≤ 34`, `f_12(13) ≤ 57`, `f_12(14) ≤ 124`.

Every matrix in `data/wave14a/codes.json` was checked by exhaustive Gray-code enumeration of all `2^N - 1` nonzero messages (`scripts/verify_wave14a.py`). A generator is accepted only when `rank_{F_2}(G) = N` and no nonzero weight is divisible by 12.

## What the search ruled out

Columns are vectors in `F_2^N`. A move that deletes `d` columns of a verified code and adds fewer new columns, leaving the other columns frozen, was exhausted for the small cases below. None of them is a valid shorter code.

| `N` | base `s` | delete | add | target `s` | combinations | result |
|---:|---:|---:|---:|---:|---:|---|
| 12 | 34 | 2 | 1 | 33 | 561 | none |
| 12 | 34 | 3 | 1 | 32 | 5,984 | none |
| 13 | 57 | 2 | 1 | 56 | 1,596 | none |
| 13 | 57 | 3 | 1 | 55 | 29,260 | none |
| 14 | 124 | 2 | 1 | 123 | 7,626 | none |

One- and two-coordinate punctures of the three verified codes also fail: **0** punctures keep both full rank and zero bad words (`34`, `57`, and `124` coordinates, and every pair).

## Multi-column annealing and partial-column repair

`scripts/wave14a_search.cpp` keeps the weight of every nonzero message and accepts 1-, 2-, and 3-column replacements. `scripts/wave14a_repair.py` freezes `s - k` columns and hands the remaining `k` columns to CaDiCaL or CP-SAT.

Exact defects observed in this wave:

| search | `N` | `s` | best bad | rank |
|---|---:|---:|---:|---:|
| random systematic annealing, 13,028,420 iterations | 12 | 33 | 27 | 11 |
| annealing from an identity puncture of the length-34 code | 12 | 33 | 1 | 11 |
| annealing from a simplex-column puncture | 12 | 33 | 6 | 12 |
| exhaustive 1-column repair of that length-33 matrix | 12 | 33 | 1 | 11 |
| random systematic annealing | 12 | 26 | **1** | 12 |

The length-26 matrix has a single bad codeword, of weight 12, on message `0x45b`. Its columns are in `data/wave14a/hunt_summary.json`. CP-SAT repair of five free sets (`k = 4` three times, `k = 5` twice, 8 seconds each) returned no feasible completion. One CaDiCaL attempt on the first length-33 puncture, freeing 4 columns, also returned no model (1.43 s). These runs are timeouts or empty searches of particular free sets. They are not UNSAT proofs.

## What is proved here

Proved by exhaustive enumeration of the stored generators:

* `f_12(12) ≤ 34`
* `f_12(13) ≤ 57`
* `f_12(14) ≤ 124`

Proved by exhaustive enumeration of the listed deletions:

* no code obtained from the length-34 generator by deleting 2 columns and adding 1, or deleting 3 and adding 1, avoids weight `0 (mod 12)` at rank 12
* the same deletion pattern does not shorten the length-57 code to 56 or 55
* deleting 2 columns of the length-124 code and adding 1 does not give a length-123 code

Not proved: `f_12(12) < 34`, `f_12(13) < 57`, `f_12(14) < 124`.

## Reproduce

```
g++ -O3 -march=native -std=c++17 -o /tmp/wave14a_search scripts/wave14a_search.cpp
python3 scripts/verify_wave14a.py
```

Expected verifier lines: `VERIFIED 3/3` and `TAMPER_REJECTED 6/6`.
