# Wave 19b: Z/6Z matching-vector constant and finite curve

Normalization used throughout:

```
|F| = exp( (c - o(1)) (log n)^2 / log log n )
```

where `n` is the ambient dimension and `exp`, `log` are any inverse pair.

## Verified finite record breaks

`scripts/verify_wave19b.py` rebuilds each family as raw `Z/6Z` vectors and checks every inner product.

| witness | dimension | size | best published size at that dimension | published source |
|---|---:|---:|---:|---|
| overlap-d2-k5-N10 | 45 | 252 | 64 | Veronese, h=6, dimension 42 |
| overlap-d2-k6-N13 | 78 | 1716 | 462 | collapsed Kutin, t=6, N=11, dimension 67 |
| overlap-d2-k8-N16 | 120 | 12870 | 2002 | collapsed Kutin, t=6, N=14, dimension 106 |

Verifier output: `VERIFIED 3/3`, `TAMPER_REJECTED 9/9`.

The published comparison uses the stronger collapsed Kutin embedding: one `Z/6Z` coordinate per subset whose binomial coefficient is nonzero mod 6. The uncollapsed Grolmusz/Kutin universe is larger, so these beats also beat the uncollapsed finite curve.

At dimension 20 the constructions checked here do not beat the Veronese family of size 32 in dimension 16. The verified beats above start at dimension 45 and continue through the checked range up to dimension 120.

## Construction

Fix integers `N`, `k`, and coefficients `c_0, c_1, c_2` in `Z/6Z`. Coordinates are the 2-subsets of `[N]`, so the dimension is `binom(N, 2)`. The family is indexed by the `k`-subsets `E` of `[N]`.

- `V_E[S] = 1` if the 2-subset `S` is contained in `E`, else `0`.
- `U_E[S] = c_r` where `r = |S ∩ E|`.

The inner product depends only on `s = |E ∩ F|`:

```
<U_E, V_F> ≡ c_2 binom(s, 2) + c_1 s (k - s) + c_0 binom(k - s, 2)  (mod 6)
```

The three verified witnesses use:

- `k=5`, `(c_0, c_1, c_2) = (1, 1, 0)`
- `k=6`, `(c_0, c_1, c_2) = (1, 2, 0)`
- `k=8`, `(c_0, c_1, c_2) = (1, 2, 0)`

In each case the diagonal value at `s=k` is `0` and every value for `s=0,...,k-1` is nonzero. The verifier does not trust this formula: it checks the raw vectors.

The same overlap rule stays polynomial, `binom(N, k)` vectors in dimension `binom(N, 2)` for fixed `k`. A scan of this degree-2 rule found no working uniformity above `k=8`. It does not change the asymptotic constant.

## Asymptotic constant

Grolmusz, Combinatorica 20 (2000), constructs a symmetric `Z/6Z` family, via a set system, of size

```
exp( c (log n)^2 / log log n ).
```

Remark 1.1 of that paper says `c` is roughly `p_r^{-r}`. For modulus 6 one has `r=2` and `p_r=3`, so `c ≈ 1/9`.

Kutin, Combinatorics, Probability and Computing 11 (2002), reads the all-dimension constant in Grolmusz as `1/(2 r p^{2r} r^{r-1})`. For `r=2`, `p=3` that expression is `1/648`. Kutin's own theorem gives every constant `c < r^{-r} = 1/4`, for infinitely many dimensions. The optimizing exponent in Kutin's construction is `a = 3/2`: the ground set has size about `t^{3/2}`, the sets have size `t-1`, and the Barrington-Beigel-Rudich polynomial has degree about `sqrt(t)`.

Bhowmick-Dvir-Lovett and Efremenko use this family. They do not raise the construction constant. The best published constant for the displayed normalization is therefore every `c < 1/4`.

The overlap witnesses above are larger than the published finite curve at dimensions 45, 78, and 120. They are polynomial families, so they do not produce an infinite family with `c > 1/4`.

## Finite Grolmusz sizes

Grolmusz Lemma 3.2, evaluated with the minimum Barrington-Beigel-Rudich degree, gives family size `n^n` on a universe of the exact positive-coefficient size computed in `scripts/wave19b_tables.py`. `M_G(m)` below is the largest such family whose universe is at most `m`. If no instance fits, the entry is empty.

| m | M_G(m) | universe | OR parameter n |
|---:|---:|---:|---:|
| 6 | — | — | — |
| 20 | — | — | — |
| 30 | 4 | 24 | 2 |
| 50 | 4 | 24 | 2 |
| 100 | 27 | 66 | 3 |
| 200 | 27 | 66 | 3 |
| 500 | 256 | 276 | 4 |
| 1000 | 3125 | 576 | 5 |
| 10000 | 3125 | 576 | 5 |
| 100000 | 16777216 | 95172 | 8 |
| 1000000 | 285311670611 | 672882 | 11 |

The smallest Grolmusz universe in this evaluation is 24, so `M_G(m)` is empty for every `m` from 6 through 23. The full sampled curve, together with the collapsed Kutin curve and the Veronese curve, is in `wave19b/finite_curves.json`.

## Reproduction

```
python3 scripts/verify_wave19b.py
python3 scripts/wave19b_tables.py
```
