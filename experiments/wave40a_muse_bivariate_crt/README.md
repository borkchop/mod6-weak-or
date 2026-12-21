# Wave 40A: asymmetric bivariate split-coordinate CRT

## Verdict

The split-coordinate bivariate CRT construction stays at `c <= 1/2`.
No finite instance beats the standing records
`m = 17 → 8228`, `m = 18 → 9844`, `m = 20 → 19114`, `m = 21 → 21679`,
`m = 22 → 33649`, `m = 23 → 33925`, `m = 24 → 44853`.

`python3 experiments/wave40a_muse_bivariate_crt/verify.py` prints

```
VERIFIED 3/3
TAMPER_REJECTED 3/3
```

No Lean file is added.

## CRT identity

Write a coordinate as `3 a2 + 4 a3 (mod 6)`, with `a2` in `F2` and `a3` in `F3`.
Then

```
⟨3 u2 + 4 u3, 3 v2 + 4 v3⟩ ≡ 3 ⟨u2, v2⟩ + 4 ⟨u3, v3⟩  (mod 6),
```

because the cross terms are multiples of `12 ≡ 0 (mod 6)`. The right-hand side
is `0 (mod 6)` if and only if the `F2` inner product is even and the `F3` inner
product is `0 (mod 3)`.

Index a family by pairs `(x, y)` from two constant-weight slices. On those
slices the intersection sizes determine the difference sizes
`sx = |x \ x'|` and `sy = |y \ y'|`, and `(sx, sy) = (0, 0)` if and only if
`(x, y) = (x', y')`.

## Three embeddings

**Pure split.** The `F2` features depend only on `x` and the `F3` features only
on `y`. Then the diagonal forces the `F2` side to vanish at difference `0`, and
the line `sy = 0`, `sx ≠ 0` forces the `F2` side to be nonzero at every positive
`x`-difference. The `x`-block is therefore a matching family over `F2`, and the
`y`-block is a matching family over `F3`. For a prime `p`,
`MV(p, m) ≤ 1 + binom(m + p - 2, p - 1)`, so the product size is polynomial in
the ambient dimension and `c = 0`.

**Additive coupled polynomials.** Direct-sum features on the two blocks realize

```
g2(sx, sy) = a2(sx) + b2(sy)  (mod 2),
g3(sx, sy) = a3(sx) + b3(sy)  (mod 3).
```

After translating the origin value to `(0, 0)`, covering the difference
rectangle is equivalent to: the pair sequence `s(sx) = (a2(sx), a3(sx))` avoids
`(0, 0)` and the pair sequence `t(sy) = (b2(sy), -b3(sy))`, and conversely.

**Non-additive coupled polynomials.** A term `binom(sx, i) binom(sy, j)` with
`i ≥ 1` and `j ≥ 1` needs mixed monomials. The monomial dimension is the
product of the two block dimensions.

Shared-coordinate CRT packing uses `m = max(m2, m3)`. Direct sum uses
`m = m2 + m3`. When the two lengths agree, shared packing halves the dimension.
That replaces `m` by `2m` in the other accounting, and
`(log m)^2 / log log m` changes only by a lower-order term. Shared packing does
not double `c`.

## Why additive covering cannot put both weights at the univariate cap

Let `p3(d)` be the longest initial nonzero run of a degree-`≤ d` polynomial over
`F3` that vanishes at `0`. The standing pure-ternary wall gives
`p3(d) ≤ 2d + 1`.

Suppose both blocks use ternary degree `d3`, and both difference lengths exceed
`p3(d3)`. Then `a3` vanishes at some `sx` in range. Axis survival forces
`a2(sx) = 1`, so `s(sx) = (1, 0)`. Likewise some `sy` has `t(sy) = (1, 0)`.
The two sequences collide, and the rectangle is not covered.

Hence every additive covering satisfies

```
wx ≤ p3(d3x)    or    wy ≤ p3(d3y).
```

One slice has weight `O(d)`. Its binomial size is polynomial in the block
length, hence polynomial in the ambient dimension. The other slice is an
ordinary univariate Johnson family. A polynomial factor does not change the
exponent `c`.

The univariate exponent in the repository normalization is `c = λ/4`, where
`λ = (W + 1) / ((d2 + 1)(d3 + 1))`. The derivation is the usual one: with
degree `D`, weight `Θ(D^2)`, and block length `n = D^α`, the ratio
`log M · log log m / (log m)^2` is maximized at `α = 3` and equals `λ/4`.
On the exhaustive degree range `d2, d3 ≤ 6`, the largest univariate `λ` is
`1.75`, so `c = 0.4375 < 1/2`. The additive bivariate construction inherits
that cap.

The collision was checked exhaustively for every degree pair `d2, d3 ≤ 6`:
no additive cover has both difference lengths strictly above `p3`. The
independent verifier repeats the check through degree `4`.

## Non-additive covering reaches the univariate square, and loses the exponent

For binomial degree `(2, 2)` on both moduli, an exhaustive search of all
`512 × 19683` coefficient arrays finds a pair that covers the full square
`[0, 8] × [0, 8]`. The univariate cap at those degrees is also `8`. So
non-additive polynomials can carry both weights at the univariate maximum.

The monomial embedding dimension is then a product. If each block has
dimension `m0` and size `M0`, the product family has dimension `m0^2` and size
`M0^2`, and

```
log(M0^2) / ( (log m0^2)^2 / log log(m0^2) )  →  c_univ / 2.
```

Half of a univariate exponent `≤ 1/2` is at most `1/4`.

## Asymptotic check

`asymptotics.py` evaluates

```
c_eff = log(M) · log(log m) / (log m)^2
```

on the ray `λ = 1.75`. Finite `c_eff` starts above `1/2` and decreases:
`1.022` at degree `3`, `0.652` at degree `30`, moving toward `λ/4 = 0.4375`.
A finite `c_eff > 1/2` is not the asymptotic constant.

On the same ray, the additive gap `c_eff(additive) - c_eff(univariate)` falls
from `0.106` to `0.0065`. The non-additive product `c_eff` falls from `0.644`
to `0.376` and tracks half the univariate value.

## Finite scan

The scan enumerates additive families with degrees at most `6`, block lengths
at most `32`, both shared packing and direct sum, and attainable difference
rectangles. It also enumerates pure-split families and the degree-`(2, 2)`
non-additive product families whose product dimension is at most `32`.

| m | record | best additive, both slices > 1 | best pure split | best shared additive, including a one-point slice |
|---:|---:|---:|---:|---:|
| 17 | 8228 | 1485 | 1920 | 2002 |
| 18 | 9844 | 2145 | 2312 | 3003 |
| 20 | 19114 | 4095 | 3249 | 6188 |
| 21 | 21679 | 5460 | 3800 | 8568 |
| 22 | 33649 | 7280 | 4410 | 11628 |
| 23 | 33925 | 9520 | 5082 | 15504 |
| 24 | 44853 | 12240 | 5819 | 20349 |

Every entry is strictly below the record in that row. Direct-sum dimensions
are larger, and the corresponding sizes are smaller.

Three explicit families were rebuilt and checked on every inner product:

| family | m | M |
|---|---:|---:|
| pure split, degrees `(1, 1)` | 6 | 40 |
| additive, degrees `(2, 2)`, weights `(2, 2)` | 44 | 225 |
| non-additive product, weights `(2, 2)` | 256 | 100 |

Each family has diagonal inner product `0 (mod 6)` and every off-diagonal
inner product nonzero. The same vectors, read as a direct-sum layout through
their residues mod `2` and mod `3`, satisfy the same conditions. Changing one
coordinate of the first left vector destroys the family.

## Lift sweep

The requested degrees `A = 2^a`, `B = 3^b` were converted to monomial degrees
`A - 1` and `B - 1`. Univariate covering lengths were computed exhaustively
whenever the coefficient space had size at most `2·10^6`. Larger lift degrees
are covered by the collision theorem, which does not depend on the degree.

## Replay

```bash
bash experiments/wave40a_muse_bivariate_crt/run_all.sh
```

Do not merge unless separately requested.
