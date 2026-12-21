# Wave 30C: finite Z/6Z matching-vector records

A family of size `M` in dimension `m` is a list of pairs `(u_i, v_i)` in
`(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for
`i ≠ j`.

The standing comparison values are the Wave 24D records `m = 6 → 116` and
`m = 16 → 6188`. For `m ≥ 17` the comparison value is the padded
dimension-16 size `6188`.

## Verified records

| m | previous M | verified M | construction |
|---:|---:|---:|---|
| 6 | 116 | **123** | seven compatible insertions into the size-116 table |
| 17 | 6188 | **6341** | weight-5, weight-2 and weight-16 orbits |
| 18 | 6188 | **9574** | constant-weight union |
| 19 | 6188 | **11666** | constant-weight union |
| 20 | 6188 | **15734** | constant-weight union |
| 21 | 6188 | **21679** | constant-weight union |
| 22 | 6188 | **33649** | constant-weight union |
| 23 | 6188 | **33925** | constant-weight union |
| 24 | 6188 | **44853** | constant-weight union |

The dimension-16 size `6188` was not improved. No infinite family with
leading constant strictly larger than `1/2` in
`M(m) = exp((c - o(1)) (log m)^2 / log log m)` was verified.

A constant-weight type is a 5-tuple `[w, ui, uo, vi, vo]`: on a `w`-set the
left coordinate is `ui` and the right coordinate is `vi`, and off the set
they are `uo` and `vo`. The stored recipes are:

| m | recipe |
|---:|---|
| 17 | `[5,3,4,4,5] [2,5,0,0,1] [16,3,2,4,3]` |
| 18 | `[13,0,1,1,0] [3,4,5,1,2] [2,1,5,5,1] [1,2,3,3,4] [1,2,1,5,4] [18,5,3,1,4]` |
| 19 | `[14,0,1,1,0] [1,4,5,3,5] [18,5,3,3,4]` |
| 20 | `[15,0,5,5,0] [2,4,5,3,1] [19,3,2,2,3] [19,5,4,2,5]` |
| 21 | `[5,4,5,5,4] [18,2,1,5,0]` |
| 22 | `[17,3,2,2,3] [18,1,0,1,0]` |
| 23 | `[5,3,4,4,5] [2,5,0,0,1] [22,3,2,4,3]` |
| 24 | `[19,0,1,1,0] [3,4,5,1,2] [2,1,5,5,1] [1,2,3,3,4] [1,2,1,5,4] [24,5,3,1,4]` |

The dimension-17 size is `C(17,5) + C(17,2) + C(17,16) = 6188 + 136 + 17 = 6341`.

## Verification

```bash
python3 scripts/verify_wave30c.py --recipe-dir experiments/wave30c/out \
  experiments/wave30c/out/family_m6.txt \
  experiments/wave30c/out/family_m17.txt \
  experiments/wave30c/out/family_m18.txt \
  experiments/wave30c/out/family_m19.txt \
  experiments/wave30c/out/family_m20.txt \
  experiments/wave30c/out/family_m21.txt \
  experiments/wave30c/out/family_m22.txt \
  experiments/wave30c/out/family_m23.txt \
  experiments/wave30c/out/family_m24.txt
```

The checker rematerializes every constant-weight family from its recipe,
recomputes all `M^2` inner products from the raw vectors, and rejects a
one-coordinate tamper.

## Lean

`Mod6WeakOR/MatchingVectorsZ6Wave30C.lean` proves:

* `exists_mv_m6_M123`
* `exists_mv_m17_M6341`

The dimension-6 table is checked by `decide`. The dimension-17 family is
proved from the two-level inner-product identity. The file uses neither
`sorry` nor `native_decide`.
