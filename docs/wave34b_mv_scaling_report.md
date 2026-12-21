# Wave 34B: multi-orbit Z/6Z matching vectors and the scaling family

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `python3 scripts/verify_wave34b.py`. It rebuilds
each stored family from its orbit patterns, recomputes every inner product
from the raw vectors, and rejects a one-coordinate tamper.

## Why multi-orbit unions beat `C(m, 5)`

A single translated weight-5 orbit has size `C(m, 5)`. For the standard
marks the off-diagonal inner product is a nonzero multiple of a symmetric
difference of size at most 5, and that residue is never `0` modulo 6.
Weight 5 is the largest uniform support with this property: a weight-6
uniform orbit can realize a difference of size 6, and `6 · t ≡ 0 (mod 6)`.

The same obstruction survives mixed marks. An exhaustive enumeration of
translated orbits found **no** self-compatible orbit of support 6, 7 or 8
at `m = 16, 17, 18, 20`. The alphabet included every nonzero delta in
`{0,1,2,3,4,5}^2`, so one-sided marks are covered as well. At `m = 17`,
support 9 with both deltas nonzero is likewise empty.

Unions beat `C(m, 5)` because a smaller companion orbit can be adjoined
when every relative placement has nonzero cross inner product. The
background contribution is `m · a · b`, so the admissible companions
depend on `m mod 6`. The extra vectors are exactly the companion sizes:

| m | `C(m,5)` | union | companions |
|---:|---:|---:|---|
| 16 | 4,368 | **6,188** | weight-4 orbit of size `C(16,4) = 1,820` |
| 17 | 6,188 | **8,228** | mixed 3-mark orbit of size `3 · C(17,3) = 2,040` |
| 18 | 8,568 | **9,844** | weight-3, two weight-2 orbits, and one constant pair |
| 20 | 15,504 | **19,114** | mixed 3-mark orbit of size `3 · C(20,3) = 3,420` and a weight-2 orbit of size `C(20,2) = 190` |

These four unions were checked on all `M^2` inner products.

## Exact orbit-union optima

The search enumerates every translated orbit of support at most 5, builds
the compatibility graph, and solves maximum-weight union exactly. Allowing
zero-delta marks does not add any self-compatible orbit at these
dimensions. Because supports 6 through 9 contribute no orbit, the same
sizes are optimal for every mark bound up to 8.

| m | `≤5` marks | `≤6` | `≤7` | `≤8` | standing |
|---:|---:|---:|---:|---:|---:|
| 16 | 6,188 | 6,188 | 6,188 | 6,188 | 6,188 |
| 17 | 8,228 | 8,228 | 8,228 | 8,228 | 8,228 |
| 18 | 9,844 | 9,844 | 9,844 | 9,844 | 9,844 |
| 20 | 19,114 | 19,114 | 19,114 | 19,114 | 19,114 |

The optimal patterns recovered by the search are:

- `m = 16`: `[0,1,[1,5]×5]`, `[1,1,[5,5]×4]`
- `m = 17`: `[1,2,[1,1]×5]`, `[2,1,[1,5],[1,5],[5,1]]`
- `m = 18`: `[0,1,[1,5]×5]`, `[2,1,[1,5]×3]`, `[3,2,[1,1],[4,4]]`, `[1,1,[1,4],[1,4]]`, `[1,1]`
- `m = 20`: `[1,2,[5,1]×5]`, `[0,3,[1,1],[1,1],[5,5]]`, `[1,1,[2,2],[2,2]]`

Stabilizer-broken ruin-and-recreate started from each of these unions,
deleted up to eight pairs, and refilled from one-coordinate perturbations
and support-at-most-2 candidates. No insertion increased the size.

## Explicit scaling family

For every `m ≥ 16` the family `F(m)` is the translated-orbit union selected
by `m mod 6`:

| `m mod 6` | patterns | closed form |
|---:|---|---|
| 0 | weight 5, weight 3, two weight-2 orbits, one constant | `C(m,5) + C(m,3) + 3 C(m,2) + 1` |
| 1 | weight 5, mixed weight 3, weight 1 | `C(m,5) + 3 C(m,3) + m` |
| 2 | weight 5, mixed weight 3, weight 2 | `C(m,5) + 3 C(m,3) + C(m,2)` |
| 3 | weight 5, mixed weight 3, weight 1 | `C(m,5) + 3 C(m,3) + m` |
| 4 | weight 5, weight 4 | `C(m,5) + C(m,4)` |
| 5 | weight 5, mixed weight 3 | `C(m,5) + 3 C(m,3)` |

`experiments/wave34b/scale_check.py` confirms that each residue pattern is
a matching-vector family for every `m = 16..128`, that `|F(m)|` equals the
closed form, and that `|F(m)| > C(m,5)`.

The family has polynomial size `|F(m)| = Θ(m^5)`. In the normalization

```
|F| = exp( (c − o(1)) (log m)^2 / log log m )
```

the exact asymptotic exponent is therefore

```
c = limsup (log |F(m)|) / ((log m)^2 / log log m) = 0.
```

Finite ratios such as `1.16` at `m = 17` are artifacts of polynomial size
against a slowly growing denominator. They are not a Grolmusz exponent.

## Alternative inner-product sets and asymmetric pairs

The default families are already asymmetric: marked coordinates satisfy
`u_i ≠ v_i`. Restricting the allowed off-diagonal set `S` shrinks the
orbit pool, because the weight-5 construction uses every nonzero residue.
At `m = 17` and support at most 5 the exact union sizes are:

| allowed `S` | best union |
|---|---:|
| `{1,2,3,4,5}` | 8,228 |
| `{1,3,4}` | 290 |
| `{1,2,4}` | 136 |
| `{2,4}` | 136 |
| `{1,2}` | 136 |
| `{1,5}` | 17 |
| `{1,3,5}` | 17 |
| `{1}` | 17 |
| `{3}` | 17 |

No restricted set produced a support-5 orbit, and none beat `C(17,5)`.

## Covering pairs

In the covering normalization `λ = (W+1) / ((d_2+1)(d_3+1))`, exhaustive
search through binary degree 6 and ternary degree 5 reached `λ = 1.75`.
The ternary seeds of degree `3^b` give

| degree | first zero | `λ` |
|---:|---:|---:|
| 9 | 19 | 1.900000 |
| 27 | 55 | 1.964286 |
| 81 | 163 | 1.987805 |
| 243 | 487 | 1.995902 |

No checked covering pair has `λ > 2`. Combined with the polynomial orbit
family, this run does not push the matching-vector constant strictly past
`c = 1/2`.

## Replay

```bash
python3 scripts/verify_wave34b.py
python3 experiments/wave34b/scale_check.py
python3 experiments/wave34b/cover.py
```

Do not merge unless separately requested.
