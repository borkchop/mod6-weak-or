# Wave 13C: non-symmetric weak-OR ceiling

**Verdict: KILL.**

Block-symmetric witnesses beat the exact symmetric origin-degree ceiling by at most `+1` on the pairs that finished. The ratio `N_found / N_sym` stays `1` on `(2,2)` and `(3,3)`, and the only certified strict improvement is `(4,3)`: `16/15`. That is `N_sym + O(1)`. It does not point at a non-symmetric `o(sqrt N)` construction, and it does not beat the Barrington–Beigel–Rudich `O(sqrt N)` upper bound on the degree of weak-OR mod 6.

No Lean code was added.

## What `N_sym` means here

`|S_N|` is divisible by `3` for `N >= 3`, so a separator cannot be averaged over `S_N` in `F_3`. A symmetric binomial separator

`P(w) in span{C(w,0), ..., C(w,K)} mod 3`

is sufficient for `o_{F_3}(Z(q)) <= K`, and it is not necessary.

Two ceilings are recorded:

- `N_sep(d,K)`: largest `N` with a symmetric `q` of `F_2`-degree `<= d`, `q(0)=0`, and a symmetric binomial separator of degree `<= K`. Exact for every `d in 1..7`, `K in 1..6`. Recomputed by `scripts/verify_wave13c.py`, including the check that `N_sep+1` has no such separator.
- `N_sym(d,K)`: largest `N` with a symmetric `q` of degree `<= d` and true (unrestricted) origin degree `<= K`. Exact only for the cells whose failure at `N_sym+1` was certified by the bit-packed interpolator over every symmetric mask. Those cells are listed below. Every other cell has the verified lower bound `N_sym >= N_sep` and was not certified above it.

## Exact `N_sep(d,K)`

| d \\ K | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 3 | 5 | 7 | 9 | 11 | 13 |
| 2 | 4 | 8 | 8 | 10 | 14 | 18 |
| 3 | 7 | 11 | 15 | 19 | 23 | 27 |
| 4 | 7 | 14 | 15 | 19 | 23 | 28 |
| 5 | 9 | 17 | 17 | 21 | 29 | 37 |
| 6 | 12 | 20 | 22 | 30 | 38 | 46 |
| 7 | 15 | 23 | 31 | 39 | 47 | 55 |

## Exact true `N_sym` where the failure is certified

| (d, K) | N_sym | fails at | separator |
| --- | ---: | ---: | --- |
| (1,1)..(1,6) | 3,5,7,9,11,13 | next integer | symmetric `P` |
| (2,1) | 4 | 5 | symmetric `P` |
| (2,2) | 8 | 9 | symmetric `P` |
| (2,3) | 9 | 10 | no symmetric `P`; block `P` below |
| (2,4) | 10 | 11 | symmetric `P` also reaches 10 |
| (2,5) | 14 | 15 | symmetric `P` |
| (3,1) | 7 | 8 | symmetric `P` |
| (3,2) | 11 | 12 | symmetric `P` |
| (3,3) | 15 | 16 | symmetric `P` |
| (4,1) | 7 | 8 | symmetric `P` |
| (4,2) | 14 | 15 | symmetric `P` |
| (4,3) | 15 | 16 | symmetric `P` |
| (5,1) | 9 | 10 | symmetric `P` |
| (6,1) | 12 | 13 | symmetric `P` |
| (7,1) | 15 | 16 | symmetric `P` |

`(2,6)`, `(3,4)`, `(3,5)`, `(3,6)`, `(4,4)`, `(4,5)`, `(4,6)`, and every `(5,K)` for `K>=2`, `(6,K)` for `K>=2`, `(7,K)` for `K>=2` were not certified past `N_sep`. The search was stopped before those unrestricted checks finished.

## Verified witnesses above a ceiling

1. **`(d,K)=(2,3)`, `N=9`, symmetric `q`.** Blocks `(8,1)`, `q = C(k_1,2) + C(k_1,1)C(k_2,1)` mod 2, which is the symmetric polynomial `e_2`. `deg q = 2`, `deg P = 3`, `q(0)=0`, `P(0)=1`, `bad=0` on the lattice and on all `511` nonzero points of the cube. This is why `N_sym(2,3)=9 > N_sep(2,3)=8`. It is not a non-symmetric `q`.

2. **`(d,K)=(4,3)`, `N=16`, non-symmetric `q`.** Blocks `(15,1)`. `deg q = 4`, `deg P = 3`, `bad=0` on the lattice and on all `65535` nonzero cube points. `q` is not constant on total weight. The completed unrestricted scan rejected every symmetric degree-`<=4` mask at `N=16`, so

   `N_found(4,3) = 16 > 15 = N_sym(4,3)`, ratio `16/15`.

3. **`(d,K)=(4,4)`, `N=20`, non-symmetric `q`.** Blocks `(19,1)`. `deg q = 4`, `deg P = 4`, `bad=0` on every nonzero block-weight. `q` is not constant on total weight. This beats `N_sep(4,4)=19` by 1. It does not, by itself, beat the true `N_sym(4,4)`, because an unrestricted separator for a symmetric `q` at `N=20` was not ruled out before the search stopped.

## Ratio test

Verified `N_found / N_sym` on the cells whose true symmetric ceiling is exact:

| (d, K) | N_sym | best verified N | ratio |
| --- | ---: | ---: | ---: |
| (2,2) | 8 | 8 | 1 |
| (3,2) | 11 | 11 | 1 |
| (3,3) | 15 | 15 | 1 |
| (4,3) | 15 | 16 | 16/15 |

Completed block scans with no witness above the recorded ceiling: `(2,2)` at `N=9,10,11`; `(2,3)` at `N=10,11`; `(3,2)` at `N=12,13,14`; `(3,3)` at `N=16,17`; `(3,4)` at `N=20`. `(4,5)`, `(5,5)`, and `(2,6)` were not finished.

Along `(2,2) -> (3,3) -> (4,4)` the certified ratios do not grow. `(4,4)` contributes one extra variable over `N_sep`, the same `+1` pattern as `(4,3)` and `(2,3)`.

## Verifier

`scripts/verify_wave13c.py` reloaded every saved symmetric witness and every saved block witness.

```
VERIFIED 45/45
TAMPER_REJECTED 132/132
SYM_SEPARATOR_TABLE_OK 42
```

`45 = 42` symmetric-separator witnesses plus the three block witnesses above. Each tamper (constant term of `P`, zero-weight list, or replacement of `P` by `1`) was rejected.
