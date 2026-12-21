# Wave 38C: multivariate CRT covering pairs

This note records the covering condition, the tensor growth constant, and
the finite search over `r = 2, 3, 4` variables. No stored witness satisfies
`lambda > 2`.

## Univariate constant

A univariate covering pair is a binomial-basis function `g2` over `F_2` and
a binomial-basis function `g3` over `F_3`, both zero at weight `0`, such
that every weight `s` with `1 <= s <= W` has `g2(s) != 0` or `g3(s) != 0`.
If the binomial degrees are `d2` and `d3`, the constant used by the slice
construction is

```
lambda = (W + 1) / ((d2 + 1)(d3 + 1)).
```

The denominator counts binomial monomials through those degrees, including
the constant monomial. Wave 30C reached `lambda = 1.995902` at ternary
degree 243. The alternating ternary seed of degree `3^b` has first common
zero `2 * 3^b + 1`, so its constant tends to 2 from below. In that
normalization the slice asymptotics give matching-vector constant
`c = lambda / 4`, and `lambda > 2` is the threshold for `c > 1/2`.

## Multivariate covering condition

A point is an integer weight vector `s = (s1, ..., sr)` in `N^r`. The
binomial monomial of multi-index `alpha` is

```
B_alpha(s) = product_i binom(s_i, alpha_i).
```

`P2` and `P3` are linear combinations of these monomials over `F_2` and
`F_3`, with constant term 0. Evaluation of `binom(s_i, alpha_i)` modulo 2
or 3 depends on the base-2 or base-3 digits of `s_i`, so the polynomials
see residues modulo `2^a` and `3^b`. Reduction of `s` modulo 6 is only the
first-order shadow of that evaluation.

The pair covers the box `[0, W1] x ... x [0, Wr]` when every nonzero point
of the box is a non-zero of `P2` or a non-zero of `P3`. The box is the set
of blockwise difference vectors of a product of Johnson slices: if block
`i` has equal weight `w_i = W_i`, two slice members differ in block `i` by
any integer in `[0, w_i]`. A covered box is therefore the hypothesis needed
to separate distinct slice members.

`M2` and `M3` are the numbers of binomial monomials in the degree
rectangles of `P2` and `P3`, including the constant. The covered support
has size `|S| = product_i (W_i + 1)`.

## Tensor growth constant

Tensoring the pair `k` times replaces the box by its `k`-fold product and
multiplies both monomial budgets. Support and budget therefore grow as
`|S|^k` and `(M2 * M3)^k`. The per-variable growth constant is

```
lambda = (|S| / (M2 * M3))^(1/r).
```

For `r = 1` this is the univariate constant. The comparison with 2 is an
integer test:

```
lambda > 2    iff    |S| > 2^r * M2 * M3.
```

A budget-multiplicative tensor of a univariate pair keeps the same
`lambda`. The finite search therefore cannot beat the univariate constant
merely by repeating a seed.

Multinomial entropy does not raise this constant. Inside the tensor power
`S^k`, the type class of largest cardinality is the uniform type, whose
size is `|S|^k` up to the usual polynomial factor. Restricting to a thinner
type lowers the support growth.

## First-order ring model

On the ring `(Z/6Z)^r`, CRT identifies each point with a pair in
`F_2^r x F_3^r`. A reduced `P2` has individual degree at most 1, and a
reduced `P3` has individual degree at most 2, so the full budgets are
`M2 = 2^r` and `M3 = 3^r`. Every covered set has size at most `6^r`, hence
`lambda <= 1`. The explicit pair

```
P2(x) = OR(x mod 2),    P3(x) = OR(x mod 3)
```

covers all `6^r` points and attains `lambda = 1`. The exhaustive `r = 2`
scan and the sampled `r = 3, 4` scans recorded in
`experiments/wave38c/ring_results.txt` do not exceed that value. First-order
residues alone do not reach the univariate barrier.

## Product-slice constant

Split the universe into `r` blocks of size `h`, and take the product of
slices of weights `w_i = W_i`. The matching-vector map evaluates the CRT
combination of `P2` and `P3` on the blockwise difference vector. Family
size is `product_i binom(h, w_i)` and dimension is the product of the
per-block monomial counts through the degree rectangle.

The univariate slice calculation gives `c = lambda / 4` from
`D ~ sqrt((W + 1) / lambda)`. The same calculation on the product slice
has an extra factor `r` in both `log M` and `log m`, and the quadratic
`(log m)^2` leaves

```
c = lambda / (4 r).
```

Under this map, `lambda > 2` gives `c > 1/(2r)`. The inequality `c > 1/2`
needs `lambda > 2r`. A finite constant `lambda` also keeps the weak-OR
degree at `O(sqrt(N / lambda))`, which is `O(sqrt N)`. A degree
`o(sqrt N)` would require `lambda` to grow without bound.

## Search

`experiments/wave38c/cover_search.cpp` enumerates tiny degree rectangles,
builds axis, sum, product, and tensor images of the alternating ternary
seeds, and fills the remaining time with random `P3` coefficients. For
each `P3` it solves the complementary `P2` by Gaussian elimination over
`F_2`. The scan windows are `L = 60, 20, 12` for `r = 2, 3, 4`.

The best verified boxes are tensor images of alternating ternary seeds.

| r | W | deg3 | \|S\| | M2 | M3 | \|S\|/(M2 M3) | lambda | \|S\| > 2^r M2 M3 |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 2 | (54, 54) | (54, 27) | 3025 | 1 | 1540 | 3025/1540 = 55/28 | 1.401530 | no |
| 3 | (18, 18, 18) | (18, 18, 9) | 6859 | 1 | 3610 | 6859/3610 = 19/10 | 1.238562 | no |
| 4 | (6, 6, 6, 6) | (6, 6, 6, 3) | 2401 | 1 | 1372 | 2401/1372 = 7/4 | 1.150163 | no |

The `r = 2` raw ratio `55/28 = 1.964285...` equals the univariate
degree-27 seed. The normalized constant is smaller because the `F_3`
selector that tensors the seed doubles the degree on the earlier axes.
Random and exhaustive candidates in the same windows did not beat these
boxes. No candidate satisfied `|S| > 2^r M2 M3`, and no candidate satisfied
the raw comparison `|S| > 2 M2 M3` either: `3025 < 3080`, `6859 < 7220`,
and `2401 < 2744`.

## Verification

```bash
python3 experiments/wave38c/run_wave38c.py
python3 scripts/verify_wave38c.py
```

The verifier reloads `experiments/wave38c/best_r2.json`,
`best_r3.json`, and `best_r4.json`, recomputes every binomial evaluation
on the claimed box, checks the monomial budgets, and rejects a
one-coefficient tamper and a one-step enlargement of the box. It prints
`VERIFIED`, `TAMPER_REJECTED`, `BEST_LAMBDA`, and `LAMBDA_GT_2`.

No Lean file is included. The search did not produce a witness with
`lambda > 2`.
