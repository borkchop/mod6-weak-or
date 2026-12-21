# Wave 19A: Z/6Z matching-vector records

## Verdict

The finite Z/6Z matching-vector ladder above the Wave 13D witnesses is broken at every requested dimension. Each family below was checked on all `M^2` inner products.

Grolmusz's 2000 asymptotic constant is not the last published constant, and this run does not beat the later constant. Grolmusz's implicit constant for two prime factors is `c = 1/24` in

`M(m) >= exp(c (log m)^2 / log log m)`.

Kutin (2002) already improved the set-system constant to every `c < 1/4`. The optimized matching-vector encoding in `experiments/wave19a/asymptotic_mv.py` reaches the same `1/4` ceiling. No verified construction in this run exceeds `1/4`, and no super-Grolmusz exponent was obtained.

## Finite records

`c_eff = (log M * log log m) / (log m)^2` uses the natural logarithm. Previous sizes are the Wave 13D verified witnesses, except `m = 7`, which Wave 13D did not record, and `m = 16`, whose Wave 13D witness had size 32.

| m | previous M | verified M | method | rank_F2(B) | rank_F3(A) | c_eff |
|---:|---:|---:|---|---:|---:|---:|
| 5 | 50 | 56 | non-symmetric local search | 6 | 16 | 0.7395 |
| 6 | 68 | 84 | non-symmetric local search | 5 | 22 | 0.8049 |
| 7 | — | 196 | symmetric clique search | 7 | 28 | 0.9280 |
| 8 | 45 | 170 | symmetric clique search | 7 | 36 | 0.8695 |
| 9 | 44 | 280 | symmetric clique search | 9 | 44 | 0.9188 |
| 10 | 43 | 255 | non-symmetric growth from the weight-5 family | 11 | 48 | 0.8717 |
| 12 | 41 | 792 | all weight-7 vectors, partner `1-u` | 12 | 66 | 0.9839 |
| 16 | 32 | 4368 | all weight-11 vectors, partner `1-u` | 16 | 120 | 1.1120 |

The co-diagonal ranks use the Wave 13D convention: `B_ij = 1` iff the inner product is `0 mod 2`, and `A_ij = 1` iff the inner product is `0 mod 3`.

The weight construction is the standard complement family. For dimension `m` and weight `w = m - 5`, every `u` is the 0-1 vector of a `w`-subset and `v = 1 - u`. The diagonal inner product is 0. Two distinct `w`-subsets meet in at most `w - 1` points, so the off-diagonal inner product is `w - |intersection|`, an integer from 1 to 5.

Search targets `M >= 300` at `m = 8`, and `M >= 500` at `m = 9` and `m = 10`, were not reached. The verified sizes above are the records of this run.

## Asymptotic constant

The Barrington-Beigel-Rudich polynomial of period `t = 2^a 3^b > n` vanishes modulo 6 on weights `0..n` only at 0. Strings of length `n` over an alphabet of size `s` give `M = s^n` matching vectors in dimension

`sum_{k <= d} binom(n, k) s^k`,

with `d = max(2^a - 1, 3^b - 1)`.

Three explicit families were built and checked: `(n,s) = (3,2), (4,2), (3,3)`. Their Gram ranks over `F_2` and `F_3` are smaller than the block dimension, and CRT recombination produces verified families in the Gram-rank dimension. Those finite reductions raise `c_eff` on the small instances in `rank_reduction.json`. They do not prove an asymptotic constant above `1/4`.

Residue-restricted cliques, kept for direct-sum amplification, stayed at size 7 in dimensions 6 and 7. They do not improve the asymptotic constant.

## Verification

`python3 scripts/verify_wave19a.py` reloads every stored witness, recomputes all inner products, recomputes the co-diagonal ranks, and rejects a one-coordinate tamper of each witness.
