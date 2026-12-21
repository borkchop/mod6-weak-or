# Wave 30C: Z/6Z matching vectors past the dimension-6 record

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `python3 scripts/verify_wave30c.py`. It reloads
the stored vectors and recomputes all `M^2` inner products from those
vectors. It does not call the search programs.

## Verified record

| m | previous M | verified M |
|---:|---:|---:|
| 6 | 116 | **124** |

The checker printed:

```
VERIFIED
TAMPER_REJECTED
CAPTURES 1
```

The family starts from the previously stored dimension-6 list of size 116.
Exhaustive insertion of isotropic pairs raised the size to 122. A
ruin-and-recreate pass, which deletes a few pairs and inserts again,
raised the size to 124. A second exhaustive insertion on the size-124
list found no further pair. One-coordinate tampers of the stored witness
are rejected.

`Mod6WeakOR/MatchingVectorsZ6M124.lean` proves `check124_true` and
`exists_mv_m6_M124` by `decide`. The file uses neither `sorry` nor
`native_decide`. The theorems depend on `propext` and `Classical.choice`.

## Searches that did not beat the standing records

Translated coordinate orbits of support at most 7 recovered the standing
sizes and did not beat them:

| m | standing M | orbit union |
|---:|---:|---:|
| 7 | 196 | 196 |
| 8 | 266 | 266 |
| 12 | 1211 | 1211 |
| 16 | 6188 | 6188 |
| 17 | 8228 | 8228 |
| 18 | 9844 | 9844 |
| 20 | 19114 | 19114 |
| 24 | 45357 | 45357 |

No single self-compatible orbit of support at most 7 is larger than those
standing sizes. Exhaustive insertion at dimensions 7 and 8, and sampled
insertion at dimensions 12, 16, 17, 18, 20 and 24, added no pair to the
orbit unions.

Dihedral orbits, block-wreath families, CRT-sampled codes, non-diagonal
bilinear forms, and the asymmetric two-block layouts tested here stayed
far below the standing sizes.

## Asymptotic constant

In the covering normalization
`λ = (W+1) / ((d_2+1)(d_3+1))`, a value `λ > 2` would push the matching
constant strictly past `1/2`. Exhaustive search through binomial degree 8
reached `λ = 1.75`. The alternating ternary seeds of degree `3^b` reached

| degree | first common zero | λ |
|---:|---:|---:|
| 9 | 19 | 1.900000 |
| 27 | 55 | 1.964286 |
| 81 | 163 | 1.987805 |
| 243 | 487 | 1.995902 |

Joint binary helpers of degree at most 4 did not raise those values above
2. No verified family has `λ > 2`, and no verified construction pushes the
constant strictly past `c = 1/2`.

## Replay

```bash
python3 scripts/verify_wave30c.py
python3 experiments/wave30c/cover.py
lean Mod6WeakOR/MatchingVectorsZ6M124.lean
```

Do not merge unless separately requested.
