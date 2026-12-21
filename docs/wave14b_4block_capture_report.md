# Wave 14B: 4-block / SAT repair report

Branch: `wave14b/4block-w2-and-sat-repair`.
Base: `main` @ `08f772ab2feb0364dfe5addfb2e2bfa7e1a2b9f3`.
Verifier: `python3 scripts/verify_wave14b.py`.

## New `bad = 0` captures

No new `bad = 0` witness was captured at any open wall `N > M + 1`.

Two unrestricted `bad = 0` witnesses were captured at the already-known wall `M = 6, N = 7`. Both were rechecked on all `127` nonzero inputs.

1. **`M = 6, N = 7`, unrestricted cut, `bad_inputs = 0`.**
   - `a = [2, 2, 2, 2, 2, 2, 1]`
   - `w` upper triangle, row-major `i < j`:
     `[2, 2, 2, 2, 2, 1,  2, 2, 2, 2, 1,  2, 2, 2, 1,  2, 2, 1,  4, 3,  3]`
   - Exact degrees: `deg_{F_2}(q) = 1`, `deg_{F_3}(P) = 2`.
   - File: `data/wave14b/M6_N7_cut_unrestricted.json`.

2. **`M = 6, N = 7`, unrestricted even-cross, `bad_inputs = 0`.**
   - `a = [1, 1, 1, 1, 1, 1, 1]`
   - `c` upper triangle, row-major `i < j`:
     `[0, 0, 1, 0, 0, 0,  4, 0, 1, 4, 1,  0, 1, 4, 4,  3, 3, 0,  1, 1,  1]`
   - Exact degrees: `deg_{F_2}(q) = 1`, `deg_{F_3}(P) = 2`.
   - File: `data/wave14b/M6_N7_even_cross_unrestricted.json`.

These match the degree bounds of the `w = 2` cut theorem at `M = 6` (`deg q ≤ 1`, `deg F ≤ 2` from `w · (3^r − 1) = 2`). They do not raise `N` above `7`.

## Previously known `bad = 0` baselines, rechecked here

| instance | form | `bad_lattice` | `bad_inputs` | `deg_F2(q)` | `deg_F3(P)` |
|---|---|---|---|---|---|
| `M = 6, N = 7` | 2-block `(2, 5)`, `a = [0, 1]`, `w = [4, 2, 2]` | 0 | 0 | 1 | 2 |
| `M = 12, N = 13` | 3-block `(4, 4, 5)`, `a = [2, 2, 9]`, `w = [10, 5, 8, 5, 11, 6]` | 0 | 0 | 3 | 2 |
| `M = 24, N = 25` | 2-block `(2, 23)`, `a = [0, 1]`, `w = [16, 8, 8]` | 0 | 0 | not computed (`N = 25 > 18`; lattice only) | not computed |

## Independent recheck of the supplied `bad = 1` seeds

Packing is `a`, within-block `w`, then cross `w` in pair order `(0,1), (0,2), (1,2)`. `bad` here is the number of nonzero block-lattice states with `Q ≡ 0 (mod M)`. Input counts are the binomial multiplicities of those states.

| instance | sizes | cut | `bad_lattice` | `bad_inputs` | unique bad state |
|---|---|---|---|---|---|
| `M = 6, N = 8` | `(1, 3, 4)` | `[4, 4, 3, 3, 4, 5, 3, 1, 2]` | 1 | 4 | `(0, 3, 3)`, `Q = 54` |
| `M = 12, N = 14` | `(4, 4, 6)` | `[6, 11, 11, 1, 8, 8, 5, 7, 9]` | 1 | 16 | `(3, 3, 0)`, `Q = 396` |
| `M = 12, N = 15` | `(2, 2, 11)` | `[2, 7, 5, 0, 7, 1, 10, 9, 1]` | 1 | 462 | `(0, 0, 6)`, `Q = 180` |
| `M = 24, N = 26` | `(1, 6, 19)` | `[23, 11, 0, 5, 8, 13, 2, 17, 2]` | 1 | 50388 | `(0, 0, 12)`, `Q = 1440` |

## Exact negative results at `M = 6, N = 8`

**3-block cuts, exhaustive.** Every partition of `8` into three positive parts was enumerated over all `6^9 = 10077696` assignments. The minimum `bad_lattice` is exactly `1` on every partition:

| sizes | best `bad_lattice` | one minimizer `(a, win, cr)` |
|---|---|---|
| `(1, 1, 6)` | 1 | `[0, 1, 1, 0, 0, 1, 1, 2, 3]` |
| `(1, 2, 5)` | 1 | `[0, 0, 0, 0, 1, 1, 1, 1, 0]` |
| `(1, 3, 4)` | 1 | `[0, 0, 1, 0, 0, 1, 1, 1, 1]` |
| `(2, 2, 4)` | 1 | `[0, 0, 0, 1, 1, 3, 0, 1, 1]` |
| `(2, 3, 3)` | 1 | `[1, 0, 0, 1, 1, 1, 0, 0, 1]` |

CP-SAT also returned `INFEASIBLE` for a `bad = 0` 3-block cut on sizes `(1, 3, 4)` in `0.01` s.

**4-block / 5-block CP-SAT.** `INFEASIBLE` means no `bad = 0` assignment exists for that size tuple. `UNKNOWN` means the time limit expired with no solution and no proof.

| sizes | family | result | time |
|---|---|---|---|
| `(1, 1, 3, 3)` | cut | INFEASIBLE | 0.08 s |
| `(1, 1, 2, 4)` | even_cross | INFEASIBLE | 2.90 s |
| `(1, 1, 3, 3)` | even_cross | INFEASIBLE | 0.00 s |
| `(1, 1, 1, 5)` | even_cross | INFEASIBLE | 3.21 s |
| `(1, 1, 2, 4)` | cut | UNKNOWN | 8.01 s |
| `(1, 2, 2, 3)` | cut | UNKNOWN | 8.01 s |
| `(2, 2, 2, 2)` | cut | UNKNOWN | 8.01 s |
| `(1, 1, 1, 5)` | cut | UNKNOWN | 8.01 s |
| `(1, 2, 2, 3)` | even_cross | UNKNOWN | 8.01 s |
| `(2, 2, 2, 2)` | even_cross | UNKNOWN | 8.01 s |
| `(1, 1, 1, 2, 3)` | cut | UNKNOWN | 8.00 s |
| `(1, 1, 2, 2, 2)` | cut | UNKNOWN | 8.01 s |
| `(1, 1, 1, 2, 3)` | even_cross | UNKNOWN | 8.00 s |
| `(1, 1, 2, 2, 2)` | even_cross | UNKNOWN | 8.01 s |

Z3 on the four `M = 6` 4-block cut tuples `(2, 2, 2, 2)`, `(1, 1, 2, 4)`, `(1, 2, 2, 3)`, `(1, 1, 1, 5)` returned `unknown` after `18.00` s each.

An accidental `N = 9` solve of sizes `(1, 1, 3, 4)` returned `INFEASIBLE` for both cut (`0.02` s) and even-cross (`0.00` s). That rules out only that one size tuple at `N = 9`, not every 4-block of length 9.

**Unrestricted `M = 6`.** CP-SAT with `AddModuloEquality` solved unrestricted `N = 7` (cut in `0.379` s, even-cross in `5.264` s). The same model at `N = 8` and `N = 9` returned `UNKNOWN` (cut `N = 8` timed out at `30.009` s; earlier `25` s runs on both families at `N = 8` and `N = 9` were also `UNKNOWN`). No unrestricted `bad = 0` witness was captured at `N = 8, 9, 10`.

## Other open walls

4-block cut CP-SAT at `M = 12, N = 14` on sizes `(1, 3, 4, 6)`, `(2, 2, 4, 6)`, `(1, 1, 4, 8)`, `(2, 4, 4, 4)` returned `UNKNOWN` after `10.00` s each. The same happened at `M = 24, N = 26` on `(1, 1, 6, 18)`, `(1, 5, 6, 14)`, `(2, 4, 6, 14)`.

A C++ walk started from every split of the four supplied 3-block seeds. On the five `M = 6` splits of `(1, 3, 4)` and the first `M = 12` split `(1, 3, 4, 6)`, the walk reduced or held `bad_lattice` at `1` and never reached `0` inside the allotted slices. No walk witness was saved.

## What did not move

- `M = 6, N = 8`: still open. 3-block cuts are exhausted and bottom out at `bad_lattice = 1`. Several 4-block size tuples are impossible. The remaining 4-block, 5-block, and unrestricted cases are undecided.
- `M = 12, N = 14, 15` and `M = 24, N = 26, 27, 28`: no `bad = 0` capture. Higher `N` was not pushed, because no wall `N > M + 1` broke.
- No bound improvement on `N` is claimed.

## Verifier

`scripts/verify_wave14b.py` loads every witness JSON in `data/wave14b/` plus the three baselines, recomputes `Q` on all `2^N − 1` inputs for `N ≤ 18` (and the block lattice for `N = 25`), recomputes exact degrees when the cube is enumerated, and perturbs one weight of each `bad = 0` witness. The required success lines are `VERIFIED X/X` and `TAMPER_REJECTED X/X`.
