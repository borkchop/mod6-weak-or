# Search log for K_3(12,5)

Date: 2026-12-26. Target: a ternary covering code of length 12 and radius 5
with at most 53 words. No such code was verified.

## Verified baseline

The Leaps in Bounds witness `covering-code-3-12-5-upper-54` expands to 54
words. Both independent checkers report:

- `verify_bfs`: `M=54`, `uncovered=0`, `VERIFY_OK`
- `verify.py`: `M=54`, `uncovered=0`, `covering_radius_at_most=5`, `VERIFY_OK`

The same two checkers are the acceptance test for any future `M <= 53`
claim. No YAML certificate for `M <= 53` was written.

## Structure of the 54-word code

The code is the union of two cosets of a linear `[12,3]_3` code, so its
size is a multiple of 27. Each word has private coverage 252. Deleting any
one word leaves exactly 252 holes. One coset alone has covering radius 6
and leaves 19,440 words uncovered at radius 5.

The 54-word code is not closed under scalar negation: none of its 54 words
has its negative also in the code.

## Near-covers with 53 words

| Seed | M | Uncovered |
|---|---:|---:|
| 54-word code minus one word | 53 | 252 |
| Best classic SA repair of the 598-hole patched code | 53 | 590 |
| Best patched matrix skeleton, `r=10`, 5 cosets, then 8 free words | 53 | 597 |
| Unrestricted SA / greedy | 53 | 1095–1189 |
| Scalar-orbit SA, `M=52` | 52 | 1672 |
| One coset of the 54-code plus 26 greedy words | 53 | 1317–1356 |

The 252-hole code is a 1-swap local minimum: every replacement of one word
by a hole, and 106,848 sampled replacements by points in hole balls, left
the hole count at least 252. High-temperature SA returned to 252 and did
not go below it. Ruin-and-recreate and iterated local search from this
code also stayed at 252.

A CP-SAT set-cover model on the 1,577 words at distance at most 1 from the
53-word near-cover, with `M <= 53`, returned `UNKNOWN` after 90 s and again
after 400 s. It neither found a cover nor proved the neighbourhood empty.

## Other families

- Matrix method, `r=9`, `M_s=2`: recovered a 54-word cover in 14 s.
- Matrix method, `r=9`, `M_s=1` (27 words): best 720 uncovered syndromes.
- Matrix method, `r=10`, `M_s=5` (45 words): best 224 uncovered syndromes
  (2,016 uncovered words); greedy patch to 53 words left 598 holes.
- Matrix method, `r=11`, `M_s=17` (51 words): best 527 uncovered syndromes
  (1,581 uncovered words); greedy patch to 53 words left 1,131 holes.
- Matrix method, `r=11`, `M_s=16` (48 words): best 773 uncovered syndromes.
- Amalgamated direct sum of the 18-word `K_3(9,4)` code with the Hamming
  code of length 4: every coordinate pair gave `M=54` and at least 4,860
  holes. The `K_3(9,4)` factor is not normal for this construction.
- Piecewise-constant codes with 53 words left tens of thousands of holes
  on the partitions tried.
- Selecting 53 words from the extended ternary Golay code left 4,165 holes
  after a short restricted search.
- Direct 6+6 product of the recorded `K_3(6,2)` and `K_3(6,3)` codes has
  102 words, above the standing bound.

## Conclusion

The searches above did not produce a covering of `{0,1,2}^12` by 53 or
fewer balls of radius 5. The 1960 upper bound `K_3(12,5) <= 54` is
unchanged by this run.
