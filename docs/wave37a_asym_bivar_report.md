# Wave 37A: asymmetric matching vectors and bivariate covering pairs

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `python3 scripts/verify_wave37a.py`. It reloads the
stored vectors and covering coefficients, recomputes every checked identity
from those files, and rejects a one-coordinate or one-coefficient tamper. It
does not call the search programs.

## Verifier output

```
OK seed_m6.txt m=6 M=124
OK seed_m8.txt m=8 M=266
OK seed_m12.txt m=12 M=1211
OK seed_m16.txt m=16 M=6188
OK seed_m17.txt m=17 M=8228
OK seed_m18.txt m=18 M=9844
OK seed_m20.txt m=20 M=19114
OK best_m6 m=6 M=124
OK best_m17 m=17 M=8234
OK best_cover d2=3 d3=7 W=9
OK bivar-lift-fixture m=7 M=9
VERIFIED
TAMPER_REJECTED
CAPTURES 10
```

## Finite record

| m | standing M | verified M |
|---:|---:|---:|
| 17 | 8228 | **8234** |

The dimension-17 seed is the orbit union

```
[1, 2, five marks (1,1)]
[2, 5, marks (1,1), (1,1), (5,5)]
```

of size `C(17,5) + C(17,2)·15 = 6188 + 2040 = 8228`. Sampled insertion found
two further pairs. A profile scan then added four more pairs. Every added
pair has left coordinates in `{0, 1}` and right coordinates in `{2, 5}`, so
the new vectors are asymmetric. The stored family is
`experiments/wave37a/best_m17.txt`.

The same profile scan added no pair at dimensions 8, 12, 16 or 18. Exhaustive
insertion and ruin-and-recreate did not raise the dimension-6 family past
`124`. Reed–Muller lifts, the two-block slices tested here, and the wreath
block families stayed below the standing sizes. Sampled insertion added no
pair at dimensions 18 and 20.

No Lean certificate is included. The finite record is the independently
checked witness above.

## Bivariate covering pairs

A bivariate pair `(g_2, g_3)` covers the square `[0, W]^2` when both values
vanish at `(0, 0)` and, at every other grid point, at least one value is
nonzero. The stored pair has total degrees `(3, 7)` and covers `W = 9`.
The naive ratio `(W+1)^2 / ((d_2+1)(d_3+1))` equals `3.125`. That ratio is
not the matching-vector exponent.

The sum lift `g_p(s_1, s_2) = h_p(s_1 + s_2)` turns a univariate cover of
length `W_uni` into a square of side `floor(W_uni / 2)`. For the alternating
ternary seeds this gives squares of side `9`, `27` and `81` from univariate
lengths `18`, `54` and `162`. On the small degree pairs checked by climbing,
the square side exceeded `floor(W_uni / 2)` by at most `1`.

The honest two-block lift places the family on a product slice and uses
coordinates indexed by pairs of subsets of total size at most the degree.
Its dimension equals the univariate dimension on a ground set of twice the
block length. With square side `floor(W_uni / 2)`, the resulting family is
not larger than the univariate slice of length `W_uni`. No verified
construction in this run pushes the matching-vector constant strictly past
`c = 1/2`, and no verified pair has a true bivariate growth exponent above
the univariate wall.

## Replay

```bash
python3 experiments/wave37a/make_seeds.py
python3 scripts/verify_wave37a.py
```

Do not merge unless separately requested.
