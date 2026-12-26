# Wave 15B: algebraic matching-vector families over Z/6Z

This note records the exact sizes computed and checked for Z/6Z matching-vector families in dimensions `m = 6..64`. A family of size `L` is a list of pairs `(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `scripts/verify_wave15b.py`. On the captured witnesses it printed:

```
TABLE_RECHECK_OK 59/59
VERIFIED 10/10
TAMPER_REJECTED 10/10
```

No Lean formalization was used.

## Constructions

**Classic Grolmusz.** The Yekhanin form of the canonical `S = {1, 3, 4}` family: parameters `(h, w, e2, e3)` with both primes present and `2^{e2} > sqrt(w)`, `3^{e3} > sqrt(w)`. The family size is `binom(h, w)`. The dimension is the number of multilinear monomials whose coefficient is nonzero modulo 6. `L_Grolmusz(m)` is the maximum such size among instances of dimension at most `m`.

**Optimized canonical polynomial.** The same triangular coefficient construction, allowing either prime power to be `1` and requiring only `2^{e2} * 3^{e3} > w`. Off-diagonal inner products still lie in `{1, 3, 4}`.

**Known elementary shell.** Yekhanin's nonnegative integer sphere of squared norm `m0 < 6`: every vector `w` in `{0,1,2,...}^{m-1}` with `||w||^2 = m0`, lifted by `u = (1, -w)` and `v = (m0, w)`. The reported size is the largest shell for `m0` in `1..5`. For every `m` in this range that maximum is the `m0 = 5` shell, of size `binom(m-1, 5) + (m-1)(m-2)`.

**Square-orbit families.** The same lift, but with higher squared norms. A pattern is a multiset of positive integer coordinates whose squares sum to `m0`. Two patterns are compatible when every overlap type yields a lifted inner product nonzero modulo 6 in both directions. The reported orbit size is the largest compatible set found by the bounded greedy pass in `scripts/wave15b_search.py`. Compatibility is an exhaustive enumeration of overlap types, not a sample.

## Exact baseline and captured sizes

| m | L_Grolmusz classic | L optimized S={1,3,4} | L elementary known | L orbit | orbit beats elementary |
|---:|---:|---:|---:|---:|:---|
| 6 | 5 | 5 | 21 | 50 | yes |
| 7 | 6 | 6 | 36 | 90 | yes |
| 8 | 7 | 7 | 63 | 147 | yes |
| 9 | 8 | 8 | 112 | 238 | yes |
| 10 | 9 | 9 | 198 | 378 | yes |
| 11 | 10 | 10 | 342 | 570 | yes |
| 12 | 11 | 11 | 572 | 825 | yes |
| 13 | 12 | 12 | 924 | 1155 | yes |
| 14 | 13 | 13 | 1443 | 1573 | yes |
| 15 | 14 | 14 | 2184 | 2184 | no |
| 16 | 15 | 15 | 3213 | 3213 | no |
| 17 | 16 | 16 | 4608 | 4608 | no |
| 18 | 17 | 17 | 6460 | 6460 | no |
| 19 | 18 | 18 | 8874 | 8874 | no |
| 20 | 19 | 19 | 11970 | 11970 | no |
| 21 | 20 | 20 | 15884 | 15884 | no |
| 22 | 21 | 21 | 20769 | 20769 | no |
| 23 | 22 | 22 | 26796 | 26796 | no |
| 24 | 23 | 23 | 34155 | 34155 | no |
| 25 | 24 | 24 | 43056 | 43056 | no |
| 26 | 25 | 25 | 53730 | 53730 | no |
| 27 | 26 | 26 | 66430 | 66430 | no |
| 28 | 27 | 27 | 81432 | 81432 | no |
| 29 | 35 | 35 | 99036 | 99036 | no |
| 30 | 35 | 35 | 119567 | 119567 | no |
| 31 | 35 | 35 | 143376 | 143376 | no |
| 32 | 35 | 35 | 170841 | 170841 | no |
| 33 | 35 | 35 | 202368 | 202368 | no |
| 34 | 35 | 35 | 238392 | 238392 | no |
| 35 | 35 | 35 | 279378 | 279378 | no |
| 36 | 35 | 35 | 325822 | 325822 | no |
| 37 | 56 | 70 | 378252 | 378252 | no |
| 38 | 56 | 70 | 437229 | 437229 | no |
| 39 | 56 | 70 | 503348 | 503348 | no |
| 40 | 56 | 70 | 577239 | 577239 | no |
| 41 | 56 | 70 | 659568 | 659568 | no |
| 42 | 56 | 70 | 751038 | 751038 | no |
| 43 | 56 | 70 | 852390 | 852390 | no |
| 44 | 56 | 70 | 964404 | 964404 | no |
| 45 | 56 | 70 | 1087900 | 1087900 | no |
| 46 | 84 | 126 | 1223739 | 1223739 | no |
| 47 | 84 | 126 | 1372824 | 1372824 | no |
| 48 | 84 | 126 | 1536101 | 1536101 | no |
| 49 | 84 | 126 | 1714560 | 1714560 | no |
| 50 | 84 | 126 | 1909236 | 1909236 | no |
| 51 | 84 | 126 | 2121210 | 2121210 | no |
| 52 | 84 | 126 | 2351610 | 2351610 | no |
| 53 | 84 | 126 | 2601612 | 2601612 | no |
| 54 | 84 | 126 | 2872441 | 2872441 | no |
| 55 | 84 | 126 | 3165372 | 3165372 | no |
| 56 | 120 | 252 | 3481731 | 3481731 | no |
| 57 | 120 | 252 | 3822896 | 3822896 | no |
| 58 | 120 | 252 | 4190298 | 4190298 | no |
| 59 | 120 | 252 | 4585422 | 4585422 | no |
| 60 | 120 | 252 | 5009808 | 5009808 | no |
| 61 | 120 | 252 | 5465052 | 5465052 | no |
| 62 | 120 | 252 | 5952807 | 5952807 | no |
| 63 | 120 | 252 | 6474784 | 6474784 | no |
| 64 | 120 | 252 | 7032753 | 7032753 | no |

For `m = 6, 7, 8` the captured orbit is the compatible pair of norm-41 patterns `(4,4,3)` and `(5,4)`. For `m = 9..14` it is the norm-27 pattern `(5,1,1)` together with the norm-4 pattern `(1,1,1,1)`. For `m = 15..64` the captured orbit is exactly the known elementary `m0 = 5` shell, patterns `(1,1,1,1,1)` and `(2,1)`.

## Exhaustively checked witnesses

Each row below was loaded from `data/wave15b_witnesses.json` and checked by all `L^2` inner products. Ranks are of the stored matrices over `F_2` and `F_3`.

| witness | m | L | L_Grolmusz(m) | off-diagonal residues | rank U / V over F2 | rank U / V over F3 | rank Gram F2 / F3 |
|---|---:|---:|---:|---|---|---|---|
| square-orbit-m6 | 6 | 50 | 5 | 1,2,3,4,5 | 5 / 5 | 6 / 6 | 4 / 6 |
| square-orbit-m7 | 7 | 90 | 6 | 1,2,3,4,5 | 6 / 6 | 7 / 7 | 6 / 7 |
| square-orbit-m8 | 8 | 147 | 7 | 1,2,3,4,5 | 7 / 7 | 8 / 8 | 6 / 8 |
| square-orbit-m9 | 9 | 238 | 8 | 1,2,3,4,5 | 9 / 8 | 8 / 9 | 8 / 8 |
| square-orbit-m10 | 10 | 378 | 9 | 1,2,3,4,5 | 10 / 9 | 9 / 10 | 9 / 9 |
| square-orbit-m11 | 11 | 570 | 10 | 1,2,3,4,5 | 11 / 10 | 10 / 11 | 10 / 10 |
| square-orbit-m12 | 12 | 825 | 11 | 1,2,3,4,5 | 12 / 11 | 11 / 12 | 11 / 11 |
| square-orbit-m13 | 13 | 1155 | 12 | 1,2,3,4,5 | 13 / 12 | 12 / 13 | 12 / 12 |
| square-orbit-m14 | 14 | 1573 | 13 | 1,2,3,4,5 | 14 / 13 | 13 / 14 | 13 / 13 |
| grolmusz-classic-m64 | 56 | 120 | 120 | 1,3,4 | 10 / 45 | 44 / 45 | 10 / 43 |

The Grolmusz witness is one classic instance of size 120 in dimension 56. That size equals the classic maximum at every dimension from 56 through 64, because no larger classic instance has dimension at most 64.

Families with `L > 1800` were not stored as explicit `(U, V)` lists. Their sizes in the table were recomputed from the pattern counts, and the listed patterns were rechecked for pairwise overlap safety. Those larger families were not subjected to an `L^2` dot-product pass.

## Verdict

The classic Grolmusz `S = {1, 3, 4}` maximum in this dimension range is small: `L_Grolmusz(6) = 5` and `L_Grolmusz(64) = 120`. The optimized canonical polynomial reaches `L = 252` at dimension 56 and stays there through dimension 64.

Every dimension `m = 6..64` has a captured orbit family with `L > L_Grolmusz(m)`. The nine explicit families at `m = 6..14` were exhaustively verified and also beat the known elementary `m0 < 6` shell. The largest explicit improvement over that known shell is `L = 1573` against `1443` at `m = 14`, and `L = 50` against `21` at `m = 6`.

For `m = 15..64` the best family captured here equals the known elementary shell. Those sizes beat Grolmusz, and they do not improve the known elementary construction. No asymptotic constant better than that shell was established in this range.

Reproduce the check with:

```bash
python3 scripts/verify_wave15b.py
```
