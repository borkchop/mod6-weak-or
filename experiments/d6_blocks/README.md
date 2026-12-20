# Block-symmetric joint (q, b) search at d = 6

Goal: beat the 2-block maximum N = 66 at degree d = 6 with unbalanced 3/4/5-block
profiles, i.e. find a block-symmetric mod-6 weak-OR pair on N >= 67 points.

**Verdict: no.** The 2-block and 3-block maxima are both exactly 66. Every
requested N = 67 profile is UNSAT, and every proof was checked with drat-trim.
The 4-block sweep at N = 67 was stopped part-way. It found no SAT profile, but 35
profiles of one arithmetic family timed out (see below).

## Setting

A profile `(n_1, ..., n_k)` partitions `[N]` into blocks. Block-symmetric
`q` (over F_2) and `b` (over F_3) are combinations of monomials
`prod_i e_{a_i}(B_i)` with `1 <= sum a_i <= 6`. On an input with count vector
`w`, such a monomial evaluates to `prod_i C(w_i, a_i)`. A pair is valid iff no nonzero
count vector `w` (with `0 <= w_i <= n_i`) has `q(w) = 0 mod 2` and `b(w) = 0 mod 3`. By
`countVector_reduction` this is equivalent to the Boolean statement over all
`2^N - 1` nonzero inputs.

Two monotonicity facts are used throughout:

* **Restriction.** A valid pair restricts to any sub-box. Shrinking blocks or
  dropping them preserves validity. So if every `<= k`-block profile of size
  `N` is UNSAT, so is every `<= k`-block profile of size `> N`. Any block of
  size `>= 63` is impossible, because `N_sym(6) = 62`.
* **Splitting.** Merging two blocks gives a subfamily, so `N_k <= N_{k+1}`.

## Results (d = 6)

| Claim | Status | Evidence |
|---|---|---|
| `N_sym(6) = 62` (N = 62 SAT, 63 UNSAT) | exact | exhaustive over all 2^6 * 3^6 pairs (`step0_symmetric.py`, 26 witness pairs); CP-SAT and CNF agree; (63) DRAT VERIFIED |
| 2-block N = 66 witnesses (4,62), (5,61), (6,60) | verified | `witnesses/*.json`, `verify_witness.py`: 0 violations on 314 / 371 / 426 nonzero count vectors |
| 2-block at N = 66: exactly those 3 profiles SAT | exact | all 30 partitions solved |
| 2-block max = 66 | exact | all 29 partitions of 67 UNSAT, all DRAT VERIFIED |
| 3-block max = 66 | exact | all 370 partitions of 67 UNSAT (19 s total), all DRAT VERIFIED (`drat_67_k123.tsv`) |
| (4,5,58), (4,6,57), (5,6,56) | UNSAT | included in the 3-block sweep, DRAT VERIFIED; also INFEASIBLE in independent CP-SAT runs |
| (4,5,6,52) | UNSAT | CaDiCaL 36.9 s, 84.9 MB proof, drat-trim VERIFIED (`drat_targets.tsv`) |
| (3,4,5,6,49) | UNSAT | CaDiCaL 129 s (not DRAT-checked) |
| 4-block, N = 67 | partial | 306 of 2176 partitions run before the sweep was stopped: 271 UNSAT, 35 TIMEOUT (300 s), 0 SAT |
| 5-block (1,4,5,6,51), (2,4,5,6,50), (4,5,6,7,45), (4,5,6,8,44) | TIMEOUT | 300 s |

### The hard 4-block family

All 35 4-block timeouts have the form `(1, x, y, z)` with `x ≡ y ≡ z ≡ 2 (mod 3)`.
Examples are (1,2,2,62), (1,2,5,59) and (1,5,5,56). For these profiles each range `[0..n]` of a
non-singleton block has length divisible by 3.

* SAT instances of the same shape at N = 64..66 solve in under 1 s.
  Examples are (1,2,2,59), (1,2,5,56), (1,5,5,53), (1,2,2,61), (1,2,5,58) and (1,2,8,55).
* At N = 67 the CDCL runs get stuck. On (1,2,2,62) the following all timed out:
  * CaDiCaL with the `--sat` and `--unsat` presets (900 s each);
  * CryptoMiniSat with native XOR on q (600 s);
  * a 13-cube split on the zero fiber;
  * a 512-cube split on the top-degree q coefficients.
* My unverified guess: these are UNSAT, and the proof needs a mod-3 counting
  argument that resolution handles badly.

### Low-degree ladder (same engine, exact)

`lowdeg_ladder.py`: `N_k(d)` is the exact max over `<= k` blocks.

| d | N_sym | N_2 | N_3 | N_4 | N_5 |
|---|---|---|---|---|---|
| 2 | 8 | 10 (2,8) | 10 | 10 | 10 |
| 3 | 27 | 27 | 27 | 27 | 27 |
| 4 | 36 | 36 | 36 | 36 | – |
| 5 | 53 | 53 | 53 | 53 | – |
| 6 | 62 | 66 | 66 | ≥ 66 (open: 35 timeouts) | – |

## Encodings and checks

* `cnf_solve.py` is the main engine, a compact residue-clause CNF.
  * The largest block is the fiber.
  * For each head count vector `u` it builds the fiber polynomials `alpha_j(u)` (XOR chains)
    and `beta_j(u)` (one-hot mod-3 adders).
  * Per residue class it adds `qv_u(r)` for `r` in Z/8 and `[b_u(s) = 0]` for `s` in Z/9. This works because
    `C(w, j)` mod 2 has period 8 and mod 3 has period 9 for `j <= 6`.
  * Each fiber point gets one binary clause.
  * It is solved with CaDiCaL (PySAT or the standalone binary).
* `cpsat_solve.py` is an independent direct encoding: one CP-SAT row per count vector.
* `table_solve.py` encodes each fiber as an allowed-assignment table of affine symmetric pairs.
* `cms_solve.py` is a CryptoMiniSat variant with the q side as XOR constraints.
* `cube_solve.py`, `subcube_solve.py` and `topcube.py` are cube-and-conquer experiments.
* `validate_encoding.py` checks `cnf_solve` against exhaustive enumeration of all
  `(q, b)` pairs. It covers 163 small `(d, profile)` cases (85 feasible / 78 infeasible),
  with 0 mismatches.
* `crosscheck.py` compares the CNF and CP-SAT encodings. Every case where both
  finished agrees, including the UNSAT cases (9,24,33) and (14,26,27).
* `drat_certify.py` writes the CNF, runs standalone CaDiCaL with a DRAT
  proof, and checks it with `drat-trim`.
* `verify_witness.py` is the self-contained verification gate. It checks
  `1 <= |a| <= d` for every monomial, so `q(0) = b(0) = 0` and both degrees are `<= d`. It then
  brute-forces every nonzero count vector with numpy. A tampered witness is rejected.
* `scan.py` sweeps all partitions exhaustively and resumes from `results.tsv`.

`results.tsv` holds every decided or timed-out profile. Some rows are repeated from the
targeted run.

Tools used: OR-tools 9.15, PySAT 1.9 (CaDiCaL 1.9.5), pycryptosat 5.18, and
CaDiCaL and drat-trim built from their GitHub heads.
