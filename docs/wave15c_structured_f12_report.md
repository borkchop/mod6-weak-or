# Wave 15C: structured cyclic / quasi-cyclic / Golay search for `f_12(N)`

No Lean. Every accepted generator was checked by exhaustive enumeration of all `2^N - 1` nonzero codewords (`rank_{F_2} = N` and no nonzero weight divisible by 12). The checker is `scripts/verify_wave15c.py`. Columns are integers in `F_2^N` (bit `i` is row `i`).

`f_12(N)` is the least length of a binary linear code of dimension `N` with no nonzero weight divisible by 12.

## Verified upper bounds

These four generators are in `data/wave15c/witnesses.json`. None is shorter than the bound already on record. This wave does not improve `f_12(12)`, `f_12(13)`, or `f_12(14)`.

| N | verified length | construction | status |
|---|---:|---|---|
| 12 | 34 | `I_7 ⊕ S_5` punctured at columns `{1,2,3,8}` | reproduces the record `f_12(12) ≤ 34` |
| 13 | 57 | `I_3 ⊕ C ⊕ C`, `C` that same `[27,5]` puncture | reproduces `f_12(13) ≤ 57` |
| 14 | 124 | `I_2 ⊕ (S_6 drop {1,2,3}) ⊕ (S_6 drop {1})` | reproduces `f_12(14) ≤ 124` |
| 15 | 125 | `I_3 ⊕ (S_6 drop {1,2,3}) ⊕ (S_6 drop {1})` | reproduces `f_12(15) ≤ 125` |

Weight sets read off the verified generators:

* `N = 12`, length 34: nonzero weights `{1,2,3,4,5,6,7,13,14,15,16,17,18,19,20,21,22,23}`. Weights 22 and 23 occur (25 and 3 times), so stacking another identity coordinate produces weight 24.
* `N = 13`, length 57: nonzero weights `{1,2,3} ∪ {13..19} ∪ {26..35}`.

## What the structured search ruled out

Run: `g++ -O3 -std=c++17 -march=native scripts/wave15c_search.cpp -o /tmp/wave15c_search`, then a 70-second run, plus two exact side checks already finished before the search was stopped. No further search was run after that.

### Punctured simplex blocks

* Every 5-subset of the 31 nonzero columns of `S_5` was deleted (`C(31,5) = 169911`). None of the resulting `[26,5]` codes has all nonzero weights outside `12Z`. So there is no length-26 safe puncture of `S_5`, and the direct sum `I_3 ⊕ C ⊕ C` cannot be shortened to 55 inside this family.
* All `4340` safe 4-deletions of `S_5` have the same nonzero weights `{13,14,15,16}` and length 27. Two copies plus `I_a` are valid for `a ≤ 3` (length `54 + a`, dimension `10 + a`) and invalid for `a ≥ 4`, because `4 + 16 + 16 = 36`.
* `S_3` with up to 4 deletions, `S_4` with up to 6, and `S_6` with up to 3 were enumerated. Direct sums of one to four of the shortest block for each distinct weight set were tested, with pair length at most 160, triple length at most 120, and quadruple length at most 100. The combiner accepted no code of dimension 16, 18, or 20 inside those caps. The shortest verified codes it did accept are the four rows above.

### Quasi-cyclic systematic circulants

Generator shape `[I_{n_1} ⊕ I_{n_2} (⊕ I_{n_3}) | circulant rows]`, parity width `w = 4..12`, balanced 2-part and 3-part splits, `N = 12..16`. Widths with search space `≤ 2^{22}` were exhaustive; larger widths were strided down to `2^{22}` seeds. Survivors: **0**. In particular, every 2-circulant and 3-circulant of this form with length `18..24` fails for `N = 12`, and every such code of length `20..28` fails for `N = 16`.

### Extended Golay `[24,12,8]`

The cyclic generator `g(x) = x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1`, extended by overall parity, has weight distribution

`0:1, 8:759, 12:2576, 16:759, 24:1`.

Adding columns keeps weights 8 and 16 off multiples of 12 for `k ≤ 3` added columns; the only obstruction is a weight-12 or weight-24 codeword orthogonal to every new column.

* `k = 1`: all 4095 nonzero columns, no solution.
* `k = 2`: all 4095 choices of the first column, the linear system for the second is inconsistent every time.
* `k = 3`: all `8386560` unordered pairs, then the linear system for a third column. Consistent systems: **0**. There is no `[27,12]` code of the form Golay plus three columns.
* Replacing any one of the 24 Golay columns by any of the 4096 vectors in `F_2^{12}`: no solution.

## Bottom line

Verified, and no shorter:

* `f_12(12) ≤ 34`
* `f_12(13) ≤ 57`
* `f_12(14) ≤ 124`
* `f_12(15) ≤ 125`

No new upper bound at `N = 16, 18, 20, 24`. The families above do not contain a shorter code than these four.
