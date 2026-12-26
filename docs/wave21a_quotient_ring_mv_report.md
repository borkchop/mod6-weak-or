# Wave 21A: quotient-ring weight-slice matching vectors over Z/6Z

This note records constant-weight slice families for Z/6Z matching vectors. A family of size `M` in dimension `m` is a list of pairs `(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `scripts/verify_wave21a.py`. On the stored witnesses it printed:

```
TABLE_RECHECK_OK 55/55
VERIFIED 6/6
TAMPER_REJECTED 6/6
```

No Lean formalization was used.

## Construction

On the slice `S = {x in {0,1}^n : |x| = 5}`, the deficit

```
G_xy = 5 - <x, y>
```

is `0` when `x = y` and lies in `{1,2,3,4,5}` when `x ≠ y`. The same matrix is the Gram matrix of the lift `u = (5, -x)`, `v = (1, x)` in dimension `n+1`.

The quotient relation `|x| = 5` is not needed to define that lift, but the exact CRT ambient dimension is the Gram rank after reducing modulo 2 and modulo 3:

```
m = max(rank_F2(G), rank_F3(G)).
```

Those ranks were computed exactly by feature elimination in `scripts/wave21a_mv.cpp`. The compressed vectors are the CRT lifts of rank factorizations of `G` over `F_2` and `F_3`. For every stored witness, the compressed Gram matrix was checked against the deficit matrix on all `M^2` pairs.

Weight 4 and weight 3 slices were ranked as well. On every dimension `m = 10..64`, the best slice family found here is a weight-5 slice.

## Explicit witnesses

Each row was loaded from `data/wave21a_witnesses.json` and checked by all `M^2` inner products.

| witness | n | w | m | M | rank Gram F2 / F3 | Wave 15B | elementary | Grolmusz |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| slice-n10-w4 | 10 | 4 | 9 | 210 | 8 / 9 | 238 | 112 | 8 |
| slice-n11-w5 | 11 | 5 | 10 | 462 | 10 / 10 | 378 | 198 | 9 |
| slice-n12-w5 | 12 | 5 | 12 | 792 | 12 / 12 | 825 | 572 | 11 |
| slice-n13-w5 | 13 | 5 | 13 | 1287 | 12 / 13 | 1155 | 924 | 12 |
| slice-n14-w5 | 14 | 5 | 14 | 2002 | 14 / 13 | 1573 | 1443 | 13 |
| slice-n17-w5 | 17 | 5 | 16 | 6188 | 16 / 16 | 3213 | 3213 | 15 |

The `m = 10`, `m = 13`, `m = 14`, and `m = 16` witnesses beat the Wave 15B family at the same dimension. The `m = 12` witness beats the elementary shell and Grolmusz, and it stays below the Wave 15B orbit size 825. The `m = 9` witness beats the elementary shell and Grolmusz, and it stays below the Wave 15B orbit size 238.

## Rank table and induced sizes

For weight 5, the exact ranks are stored in `data/wave21a_witnesses.json`. The induced size at dimension `m` is the largest `binom(n, 5)` whose CRT rank is at most `m`. Families larger than the stored witnesses were rank-certified by that computation. They were not written out as explicit `(U, V)` lists, and they were not given an `M^2` dot-product pass.

| m | n | M | rank dim | Wave 15B | elementary | Grolmusz | beats Wave 15B |
|---:|---:|---:|---:|---:|---:|---:|:---|
| 10 | 11 | 462 | 10 | 378 | 198 | 9 | yes |
| 11 | 11 | 462 | 10 | 570 | 342 | 10 | no |
| 12 | 12 | 792 | 12 | 825 | 572 | 11 | no |
| 13 | 13 | 1287 | 13 | 1155 | 924 | 12 | yes |
| 14 | 14 | 2002 | 14 | 1573 | 1443 | 13 | yes |
| 15 | 15 | 3003 | 15 | 2184 | 2184 | 14 | yes |
| 16 | 17 | 6188 | 16 | 3213 | 3213 | 15 | yes |
| 17 | 17 | 6188 | 16 | 4608 | 4608 | 16 | yes |
| 18 | 18 | 8568 | 18 | 6460 | 6460 | 17 | yes |
| 19 | 19 | 11628 | 19 | 8874 | 8874 | 18 | yes |
| 20 | 20 | 15504 | 20 | 11970 | 11970 | 19 | yes |
| 24 | 24 | 42504 | 24 | 34155 | 34155 | 23 | yes |
| 28 | 29 | 118755 | 28 | 81432 | 81432 | 27 | yes |
| 32 | 32 | 201376 | 32 | 170841 | 170841 | 35 | yes |
| 40 | 41 | 749398 | 40 | 577239 | 577239 | 56 | yes |
| 48 | 48 | 1712304 | 48 | 1536101 | 1536101 | 84 | yes |
| 56 | 56 | 3819816 | 56 | 3481731 | 3481731 | 120 | yes |
| 64 | 64 | 7624512 | 64 | 7032753 | 7032753 | 120 | yes |

Across `m = 10..64`, the slice family beats the Yekhanin elementary shell and classic Grolmusz at every dimension, and it beats the Wave 15B record at 53 of those 55 dimensions. The two misses are `m = 11` (`462` against `570`) and `m = 12` (`792` against `825`).

At `m = 48` the rank-certified size is `1712304`, against the Wave 15B elementary size `1536101` and the earlier CRT tensor size `17052`.

## Asymptotic comparison

The weight-5 slice has size `binom(n, 5)` and CRT dimension on the order of `n`. The induced function is therefore `M(m) = Theta(m^5)`. The Yekhanin elementary shell is also `Theta(m^5)`. In the computed range the slice is larger at every `m = 10..64`, by the margin `binom(n, 5) - binom(m-1, 5) - (m-1)(m-2)` after the rank drop recorded above.

Classic Grolmusz has size `exp(c (log m)^2 / log log m)`. That quantity is smaller than the slice family throughout `m = 10..64`: at `m = 64` the comparison is `7624512` against `120`. The Grolmusz expression is superpolynomial, while `Theta(m^5)` is polynomial, so the Grolmusz family overtakes this slice for sufficiently large `m`. This wave does not improve the Grolmusz exponent `(log m)^2 / log log m`, and it does not improve the leading asymptotic constant in that exponent.

## Reproduce

```bash
g++ -O3 -std=c++17 scripts/wave21a_mv.cpp -o /tmp/wave21a_mv
/tmp/wave21a_mv witness 11 5 /tmp/slice-n11-w5.json
python3 scripts/verify_wave21a.py
```
