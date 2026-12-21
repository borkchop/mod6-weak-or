# Wave 36A: multi-block and covering-pair search for `c > 1/2`

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standing finite targets for this wave are `m = 6 → 124`,
`m = 17 → 8,228`, `m = 18 → 9,844` and `m = 20 → 19,114`. Single-block
`S_m` orbits with 6 marks were excluded from the search after the local
report that no such orbit is valid. The search instead used
`S_{m1} × S_{m2}` and wreath-product families, asymmetric complementary
supports, residue-restricted tensoring, and covering-pair compositions.

The standalone checker is `python3 scripts/verify_wave36a.py`. It
reconstructs the stored families from the weight-3 recipe, recomputes
every inner product, rechecks the covering seeds with Lucas binomials,
and rejects tampers.

## Finite search

No verified family beat the standing sizes.

Paired constant-weight types on two blocks were enumerated completely for
`m = 12, 16, 17, 18, 20`. The largest type at each of those dimensions
uses the split `1 + (m-1)` and has size `C(m-1, 5)`:

| m | best two-block size | standing size |
|---:|---:|---:|
| 17 | 4,368 | 8,228 |
| 18 | 6,188 | 9,844 |
| 20 | 11,628 | 19,114 |

Every balanced split is smaller. At `m = 20` the split `10+10` reaches
`5,400`. Complementary supports on the right block give the same maxima.
A sampled three-block scan likewise collapses to one nontrivial block.
The cross-block weight of the best two-block type stays `5`.

Wreath types on blocks of size `2` do let the number of active blocks
grow: the verified sizes are `1,792` at `m = 16`, `4,032` at `m = 18`
and `8,064` at `m = 20`. Those families are matching-vector families and
remain below the standing records.

## Tensoring

The bilinear gadget `g(a,b) = a + b + a b` is nonzero on every pair of
residues in `{1,2,3,5}`. The weight-3 family with left value `0` on a
3-set and `1` off it, and right value `1` on the 3-set and `0` off it,
has size `20` in dimension `6` and off-diagonal residues in `{1,2,3}`.
One gadget lift produces a verified family of size `400` in dimension
`48`. The lifted residues stay inside `{1,2,3,5}`, so the same gadget
applies again, but the second lift was not fully enumerated.

A greedy residue subset of the dimension-6 family of size `124` has size
`33` and lifts to size `1,089` in dimension `48`. Concatenation works for
the residue set `{1,2}`, where a dimension-6 seed of size `6` lifts to
size `36` in dimension `12`. None of these lifts beats the standing
records at the resulting dimensions.

Iterating the gadget on a seed of size `C(m,3)` squares both the size and,
to leading order, the dimension. The resulting families remain polynomial
in the dimension.

## Covering pairs

In the CRT accounting `λ = (W+1)/((d_2+1)(d_3+1))`, a value `λ > 2`
would push the matching-vector constant strictly past `1/2`.

Exhaustive search through degrees `7` reached `λ = 1.75`. The alternating
ternary seeds have first zero exactly `2d+1`:

| degree | first zero | λ |
|---:|---:|---:|
| 9 | 19 | 1.900000 |
| 27 | 55 | 1.964286 |
| 81 | 163 | 1.987805 |
| 243 | 487 | 1.995902 |
| 729 | 1,459 | 1.998630 |

Binary helpers of degree at most `6` did not raise those values above
`2`. Every ternary polynomial of degree at most `10` has first zero at
most `2d+1`. Coefficient mutations of the seeds of degrees `9`, `27` and
`81` did not move the first zero later. The verified maximum is
`λ = 1.998630 < 2`.

A raw nonzero run of a single binomial polynomial over `Z/6Z` can have
length greater than twice the degree. That length is not the CRT
quantity `λ` and is not a proof that `c > 1/2`.

## Replay

```bash
g++ -O3 -march=native -std=c++17 experiments/wave36a/search_blocks.cpp -o /tmp/search_blocks
g++ -O3 -march=native -std=c++17 experiments/wave36a/search_blocks2.cpp -o /tmp/search_blocks2
g++ -O3 -march=native -std=c++17 experiments/wave36a/cover.cpp -o /tmp/cover36a
g++ -O3 -march=native -std=c++17 experiments/wave36a/gadget_lift.cpp -o /tmp/gadget_lift
python3 scripts/verify_wave36a.py
```

The checker printed:

```
COVER_OK best_lambda=1.998630 lambda_le_2=1
VERIFIED 3/3
TAMPER_REJECTED 3/3
```

No Lean file was added. The finite records were not beaten, and `λ`
stayed at most `2`.

Do not merge unless separately requested.
