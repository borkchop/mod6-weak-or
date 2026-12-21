# Wave 43B: mixed-radix CRT polynomial kernels

This note records an exact-rank search for `Z/6Z` matching-vector families
built from non-multilinear and mixed-radix kernels. The search does not
produce a recursive family with asymptotic constant strictly above `1/2`,
and it does not beat the standing finite sizes.

## Criterion

A family of size `M` and linearized dimension `m` is compared with

```
c_sqrt = log2(M) / sqrt(m).
```

The target `c > 1/2` is the inequality `M > 2^{(1/2+eps) sqrt(m)}`,
equivalently a linearized dimension growing more slowly than `(log M)^2`
along a recursive family. A finite table with `c_sqrt > 1/2` is not such
a family.

The linearized dimension used here is the sum of the exact ranks

```
m = rank_F2(P) + rank_F3(P),
```

where `P` is the evaluation matrix of the kernel. Those ranks are computed
by Gaussian elimination. The `F2` factor vectors are lifted to multiples
of `3`, and the `F3` factor vectors are lifted to multiples of `2`. The
resulting inner product in `(Z/6Z)^m` reproduces the kernel modulo `6`.

## Kernels

The builder evaluates the following kernels and keeps a family only when
the kernel is matching: diagonal entries are `0` modulo `6`, and every
off-diagonal entry is nonzero modulo `6`.

- Boolean XOR kernels `Q(wt(x xor y))` on `{0,1}^h`.
- Johnson slices and even-weight quotients of those kernels.
- Ternary kernels `Q(d(x,y))` on `{0,1,2}^r`, where `d` is the number of
  unequal coordinates. The local inequality indicator is non-multilinear.
- Mixed alphabets `{0,1}^a x {0,1,2}^b`.
- Asymmetric CRT kernels, block-sparse selectors, and a non-symmetric
  mixed kernel.

`Q` is a symmetric covering polynomial: `Q(0) = 0` and `Q(w) != 0 (mod 6)`
for every positive distance that occurs in the family.

## Rank table

Exact ranks for the first covering polynomial found by the coefficient
search:

| family | M | rank2 | rank3 | m | c_sqrt |
|---|---:|---:|---:|---:|---:|
| boolean XOR, h=8 | 256 | 10 | 36 | 46 | 1.180 |
| boolean XOR, h=11 | 2048 | 24 | 221 | 245 | 0.703 |
| ternary r=5, degree 1 | 243 | 10 | 7 | 17 | 1.922 |
| ternary r=8, first degree-2 cover | 6561 | 112 | 54 | 166 | 0.984 |
| ternary r=9, first degree-3 cover | 19683 | 834 | not used | >=834 | <=0.494 |
| mixed a=4, b=3 | 432 | 30 | 40 | 70 | 1.046 |
| mixed a=6, b=3 | 1728 | 92 | 206 | 298 | 0.623 |

On the Boolean cube the true rank stays close to the monomial count, and
`c_sqrt` falls as `h` grows. On the ternary alphabet the true rank is far
smaller than the reduced monomial count `3^r`, but the dimension still
tracks `(log M)^2` after the covering degree rises.

The degree-3 cover first returned by the coefficient search has
`F2` rank `834` at `r=9`, confirmed by Gaussian elimination. That rank
alone already gives `c_sqrt <= 0.494`.

## Rank-minimized ternary cover

A later scan of degree-at-most-3 covers at `r=7` selected

```
Q(w) = 2*w + 3*binom(w,2)  (mod 6).
```

Its values on `w = 0..8` are `0,2,1,3,2,4,3,5,4`, and `Q(9) = 0`.
Exact ranks:

| r | M | rank2 | rank3 | m | c_sqrt | m / (log2 M)^2 |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 729 | 60 | 8 | 68 | 1.153 | 0.752 |
| 7 | 2187 | 84 | 9 | 93 | 1.150 | 0.756 |
| 8 | 6561 | 112 | 10 | 122 | 1.148 | 0.759 |

The measured ranks match `rank2 = 2*r*(r-1)` and `rank3 = r+2` on this
range. The emitted families at `r=7` and `r=8` were reloaded from the raw
`Z/6Z` vectors and checked on every ordered inner product.

This cover is not a recursive family. It stops being matching at length
`9`, because distance `9` is a zero of `Q` modulo `6`. The finite ratios
therefore do not establish `c > 1/2`.

## Finite records

No constructed family beat a standing size:

| m | standing M | best constructed M at that dimension |
|---:|---:|---:|
| 17 | 8244 | 243 |
| 23 | 33925 | 64 |

Padding a smaller family with zero coordinates only increases `m`.

## Verification

```bash
bash experiments/wave43b/run.sh
```

The standalone verifier reloads the stored vectors, recomputes every
ordered inner product modulo `6`, and rejects a one-coordinate tamper.
The recorded verdict is

```
VERIFIED
TAMPER_REJECTED
ASYMPTOTIC_C_GT_HALF no
```

No Lean file is included.
