# `e1+e2+e3` at N = 12..16: exact `o`, `d_3^{01}`, `d_3^sq`

Base `origin/main` at `08f772a`. No Lean files. Every script calls `alarm(180)`, and the whole
session ran under a 20-minute cap. Every claim below passed [`verify.py`](verify.py), which
imports none of the search code, and a tampered copy of every certificate was rejected. The
log is in [`verify.out`](verify.out).

## Definitions

Let `Z = Z(e1+e2+e3)`. By Lucas' theorem `e1+e2+e3 mod 2` depends only on `|x| mod 4`, and
**`Z = {x : |x| ≡ 0 (mod 4)}`**.

* `o` is the least degree of an F₃ polynomial P with `P(0) = 1` and `P = 0` on `Z∖{0}`.
* `d_3^{01}` is the same, with P also required to be `{0,1}`-valued on all of `{0,1}^N`.
* `d_3^sq` is the least degree of a `b` with `b(0) = 0` and `b ≠ 0` on `Z∖{0}`.

Since `1 − b²` is a `{0,1}`-valued separator of degree at most `2 deg b`, we have
`o ≤ d_3^{01} ≤ 2 d_3^sq`.

## Results

| N | `o` | `d_3^{01}` | `d_3^sq` | `dim A_3` | `dim A_4` | `dim A_5` |
|---|---|---|---|---|---|---|
| 12 | **3** | **3** | **2** | 11 | 77 | 594 |
| 13 | **3** | **4** | **2** | 0 | 78 | – |
| 14 | **3** | **5** | **3** | 0 | 14 | 378 |
| 15 | **3** | **5 or 6** | **3** | 0 | 15 | – |
| 16 | **4** | **5 or 6** | **3** | (`o = 4`) | 15 | 135 |

**At N = 14 the gap is strict:** `d_3^{01} = 5 > o = 3`, and `d_3^sq = 3 > ⌈o/2⌉ = 2`. No
degree-2 b exists. This confirms the preliminary `d_3^{01} = 5` report at N = 14. The same
lower bound `d_3^sq ≥ 3` also holds at N = 15 and 16. At N = 13 the degree-2 partner exists,
which confirms that report too.

## How each entry is certified

* **`o`.**
  * The lower bound is an F₃ dual measure `y` on `Z`. All its moments of degree ≤ `o−1` vanish
    and `y(0) ≠ 0`. The support has 65 points at D = 2 (N = 12..15) and 502 points at D = 3
    (N = 16).
  * The upper bound is an explicit separator: the particular solution of `A_o`.
* **`A_D` (`affine.py`, `f3lin.c`).** `A_D` is the affine space of separators of degree ≤ D,
  computed by bitsliced F₃ elimination in under 0.5 s.
  * `verify.py lower` re-checks that the particular solution and every basis vector lie in the
    space, and that the basis is independent.
  * It also checks completeness: the rank of `R·M`, for a random F₃ matrix `R`, is at least
    `cols − k`. So `A_D` has dimension exactly `k`.
* **`d_3^{01} ≥ 4` at N = 13, 14, 15.** `A_3` is a single point there, and that P takes the
  value 2, already at a weight-2 point.
* **`d_3^{01} ≥ 5` at N = 14, 15, 16** (`search01.py`, `dfs01.c`, `core.py`).
  * An exhaustive DFS over all `3^k` elements of `A_4` (k = 14, 15, 15) finds no `{0,1}`-valued
    P. It needed at most 138 nodes.
  * The certificate is a **core** `X`: a set of points on which every element of `A_4` takes
    the value 2 somewhere. `verify.py` brute-forces all `3^k` elements on `X`.
  * Each core is irredundant: deleting any single point lets some P avoid 2. Removing one
    point is one of the tamper tests.
* **`d_3^sq ≥ 3` at N = 14, 15, 16.** This follows from `d_3^{01} ≥ 5`: a degree-2 b would
  give the degree-≤4 `{0,1}`-valued separator `1 − b²`. As a second check, the prior
  branch's exhaustive degree-2 DFS (`prior_deg2_dfs.c`) was run at N = 12, 13 and 14. All
  three runs hit the 180 s cap (`out/dfs2_N*.txt`, rc = 124), even at N = 12 and 13, where
  witnesses exist. That check is therefore inconclusive, and no claim here relies on it.
* **Upper bounds.**
  * `b = e3` works for N = 12..16, because `C(w,3) ≢ 0 (mod 3)` for `w = 4, 8, 12, 16`.
  * Degree-2 b at N = 12 and 13 were found by `orbit_b.py`. They are S₁×S₁₁- and
    S₂×S₁₁-invariant.
  * The `{0,1}`-valued separators are: degree 3 at N = 12 (from `A_3`); degree 4 at N = 13
    (S₂×S₁₁-invariant, 268 terms); degree 5 at N = 14 (S₅×S₉-invariant, 617 terms, and
    S₃×S₁₁-invariant, 536 terms); and the symmetric `1 + 2e3 + e6 = 1 − e3²` of degree 6 for
    every N. All come from `orbit.py` or `symmetric.py`, and each passed `verify.py sepwit`.
* **Open: `d_3^{01} ∈ {5, 6}` at N = 15 and 16.** No degree-5 `{0,1}` separator exists that
  is invariant under any two-block group, or under any three-block group with smallest block
  ≤ 5. The full `A_5` is too large for the DFS within the cap (dim 135 at N = 16; at N = 14,
  dim 378 also timed out).

## The mechanism (task 3): minimal cores for D = 4

The cores are in `out/core_N{N}_D4.json`.

| N | `dim A_4` | core size | core weights |
|---|---|---|---|
| 14 | 14 | 32 | 2, 5×1, 6×10, 7×10, 9×7, 10×2, 11 |
| 15 | 15 | 35 | 5×2, 6×7, 7×10, 9×10, 10×3, 11×3 |
| 16 | 15 | 35 | 5×4, 6×5, 7×9, 9×9, 10×3, 11×4, 14 |

The obstruction sits on weights ≡ 1, 2, 3 (mod 4) next to the zero layers at 4, 8 and 12.
The heaviest weights are 6–7 and 9–10, on either side of 8. Thirty-odd points outside `Z`
already force every degree-4 separator to take the value 2.

## Files

* Solvers and searches: `f3lin.c`, `affine.py` (A_D or the dual), `dfs01.c`, `search01.py`,
  `core.py`, `symmetric.py`, `orbit.py`, `orbit_b.py`.
* Verifier and logs: `verify.py`, `verify.out`, `results.jsonl`, `orbit_results.jsonl`,
  `orbit_b_results.jsonl`.
* Certificates: `out/*.npz`, `out/*.json`.
* The prior branch's DFS is included as `prior_deg2_dfs.c`.

Reproduce: `gcc -O3 -march=native -shared -fPIC -o libf3.so f3lin.c`, the same for
`libdfs.so` from `dfs01.c`, then `python3 affine.py 14 4`, `python3 search01.py 14 4`,
`python3 core.py 14 4` and `python3 verify.py lower 14 4`.
