# Wave 26C: norm-form and algebraic-geometric weak-OR pairs

## Verdict

No new mod-6 weak-OR record and no `o(sqrt N)` family.

Standing records used as the comparison line:

| degree | standing N |
|---:|---:|
| 2 | 10 |
| 3 | 27 |
| 4 | 36 |
| 5 | 53 |
| 6 | 66 |

The searches below reproduce the degree-2 record `N = 10` and the degree-3 record `N = 27`. They do not produce `d = 2` at `N = 11`, `d = 3` at `N = 28`, `d = 4` at `N = 37`, `d = 5` at `N = 54`, or `d = 6` at `N = 67`.

Lean was not added: there is no new verified record and no infinite family below the square-root exponent.

## What was tested

A weak-OR pair is a binary polynomial `q` and a ternary polynomial `F`, both of degree at most `d` and both zero at the origin, with no nonempty common zero on `{0,1}^N`.

The Wave 26C constructions were:

* reverse-pair integer polynomials `a sum x_i + b sum x_i x_{N-1-i}`;
* two-block and three-block parity / squared-weight pairs, including linear repairs;
* linear embeddings of `{0,1}^N` into `F_{2^k}` and `F_{3^l}`, with Gold, cubic and higher trace-power pullbacks;
* dual sketches whose ternary partner is a trace power or a quadratic character;
* `F_4` pair norms, Hermitian relative norms, and absolute field norms;
* Fano, `AG(3,2)` and `PG(3,2)` incidence quadratics;
* Paley graphs and circulant quadratics;
* one-bit extensions of the degree-2 `N = 10` seed and the degree-3 `N = 27` seed.

Each explicit pair that claimed to be weak-OR was checked on the full Boolean cube, except the symmetric degree-3 pair at `N = 27`, which is constant on weights and was checked for every weight `1..27`. Sample-clean candidates at `N = 28` were required to survive a full cube check before any record claim. None survived the sample filter.

## Degree obstruction for absolute norms

On the polynomial basis of `F_{2^k}`, the pullback of the absolute norm is the OR function of the `k` bits. Its algebraic normal form has degree `k`. The measured degrees are:

| k | N | degree of the norm pullback |
|---:|---:|---:|
| 3 | 3 | 3 |
| 4 | 4 | 4 |
| 5 | 5 | 5 |

A low-degree detector of "`s(x) = 0`" therefore cannot be the absolute norm itself. Relative quadratic norms do pull back to degree 2, and the `F_4` pair-norm sum reaches `N = 10` at degree 2, matching the standing record and not passing it.

Kloosterman sums on `F_{2^k}` for `k = 3,4,5` have no zeros, so the zero indicator is constant and gives no pair.

Quadratic-character pullbacks of linear embeddings into `F_{3^l}` can have low degree (`2` for `l = 2`, `N = 8`; `3` for `l = 3`, `N = 12`). In the scanned range they did not beat the standing records. The closest reverse-pair / character combination at `N = 10`, `l = 4` still had 5 common zeros.

## Finite censuses

Reverse-pair coefficients `a,b` in `{0,...,5}` give degree-2 weak-OR pairs at `N = 8,9,10` only for `(a,b) = (1,5)` and `(5,1)`. The same scan has zero hits at `N = 11,12,13,14`.

Circulant quadratics, with one linear coefficient and one coefficient for each cyclic distance, were enumerated completely:

| N | pairs checked | weak-OR hits |
|---:|---:|---:|
| 6 | 1296 | 58 |
| 7 | 1296 | 22 |
| 8 | 7776 | 28 |
| 9 | 7776 | 0 |
| 10 | 46656 | 6 |
| 11 | 46656 | 0 |
| 12 | 279936 | 0 |

One `N = 10` witness is linear coefficient `1` over `F_2` and `2` over `F_3`, with pair coefficient `1` on distance `5` only.

The restricted one-bit extension of the reverse-pair seed — all `2048` binary choices for the new linear and pair coefficients, and `12` ternary patterns — has `24576` pairs, `0` hits, and a minimum of `1` common zero.

A linear / star extension of the symmetric degree-3 pair from `27` bits to `28` bits was scanned for `98568` parameter choices. The minimum number of common zeros was `1`. This does not rule out an unrestricted degree-3 pair at `N = 28`.

## Asymptotic reading

These constructions stay inside the square-root regime.

* Absolute norms have pullback degree equal to the number of embedded bits.
* A binary polynomial that depends only on a rank-`r` linear image vanishes on the whole kernel, so the complementary degree must grow with `N - r`.
* Circulant and block families that reached `N = 10` at degree `2` did not continue to `N = 11`.
* Trace-power pullbacks of fixed 2-weight keep degree bounded while the scanned `N` stays `O(1)`, which is a finite check, not a family with `N / d^2 -> infinity`.

No construction in this wave gives degree `N^{1/2 - eps}` on an infinite set of arities.

## Replay

```
g++ -O2 -std=c++17 -o /tmp/wave26c_verify experiments/wave26c/verify.cpp
/tmp/wave26c_verify
python3 -u -B experiments/wave26c/verify.py
```

Both checkers rebuild the witnesses from the definitions in this note. They do not read the search logs.

Search logs, if regenerated:

```
g++ -O2 -std=c++17 -o /tmp/search_ag experiments/wave26c/search_ag.cpp
/tmp/search_ag 170
g++ -O2 -std=c++17 -o /tmp/search_circulant experiments/wave26c/search_circulant.cpp
/tmp/search_circulant 170
```

The unstructured partner local search in `search_partner.cpp` did not recover the known degree-2 partner at `N = 10`. Those local-search rows are not negative certificates. The separator computation on that same zero set found no separator of degree `2` or `3`, and a separator of degree `4`, which is consistent with a degree-2 partner whose square has higher degree.
