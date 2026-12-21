# Wave 26F: Razborov–Smolensky hybrid on `Z(q)`

## Verdict

The Razborov–Smolensky approximation argument, restricted to the zero set
`Z(q)` and combined with the separator `1 - F^2`, does **not** prove
`d = omega(log N)` for unrestricted mod-6 weak-OR pairs. The
Tardos–Barrington bound `d = Omega(log N)` remains the unrestricted baseline.
No Lean lemma is added.

The computation was stopped at the wall-clock cap. Locked exact ranks are in
`rank_small.tsv`, `rank_n27.tsv`, and `hybrid.tsv`. The `N = 27` scan finished
through degree `3`. Degree `4` at `N = 27`, random degree-`3` samples at
`N = 27`, and the `N = 36` / `N = 66` samples did not finish and are not
claimed.

## Why the hybrid does not raise the degree

A degree-`d` pair has `|Z(q)| >= 2^{N-d}`. On that set, a weak-OR partner
satisfies `F(x)^2 = OR(x)`, so `1 - F(x)^2` is the origin indicator.

Three ceilings block a dimension contradiction.

1. **Restriction rank cannot exceed the monomial count.** If `R_k(Z(q))` is
   the `F_3`-rank of the monomials of degree at most `k` on `Z(q)`, then
   `R_k(Z(q)) <= sum_{j<=k} binom(N, j)` for every `q`. The inequality
   `R_k > binom(N, <= d)` is impossible for `k <= d`.

2. **Full-cube approximation does not constrain the partner.** Razborov and
   Smolensky bound constant-error approximation of OR or MAJ, and that
   approximation needs degree `Omega(sqrt(N))`. The error is not
   `exp(-O(d))`. A weak-OR partner is required to match OR only on `Z(q)`.
   On the locked witnesses, `F^2` equals OR on all of `Z(q)` and agrees with
   OR on only `0.63` to `0.74` of the full cube. The disagreement sets have
   size `10`, `270`, `1090`, and `23952`, all larger than the complementary
   budget suggested by density `2^{-d}`. Those errors can sit outside `Z(q)`.

3. **Multiplication by `F^2` adds at most one dimension.** On `Z(q)`,
   `F^2` is `0` at the origin and `1` elsewhere. For
   `V_k = span` of degree-`<= k` monomials on `Z(q)`, the products `m F^2`
   lie in `V_{k+2d}`. The measured join rank of `V_k` and `F^2 V_k` is either
   `R_k` or `R_k + 1`. The extra direction appears exactly while the origin
   indicator is still outside `V_k`. Once the origin degree is reached,
   `rank(F^2 V_k) = R_k - 1` and the join rank equals `R_k`. The join stays
   far below `sum_{j<=k+2d} binom(N, j)`.

The identity `g(x) = g(0)(1 - F(x)^2) + g(x) F(x)^2` holds on `Z(q)` for every
function `g`. For a non-constant monomial it reduces to `m(x) = m(x) F(x)^2`,
which does not lower degree.

## Exact ranks

`D_k = sum_{j<=k} binom(N, j)`, including the constant monomial. Rank is over
`F_3`.

| zero set | `N` | `|Z|` | origin degree | ranks |
|---|---:|---:|---:|---|
| parity, `d = 1` | 5 | 16 | 2 | `R_k = D_k` for `k <= 1`, then `R_k = 16` |
| matching, `d = 2` | 10 | 496 | 4 | `R_k = D_k` for `k <= 4`; `R_5 = 496` |
| full cube | 10 | 1024 | — | `R_k = D_k` for `k <= 4` |
| `e1+e2+e3`, `d = 3` | 16 | 16512 | 4 | `R_k = D_k` for `k <= 3`; `R_4 = 2502 < 2517` |
| `e1+e2+e3`, `d = 3` | 27 | 33550336 | `<= 6` | `R_k = D_k` for `k <= 3`: `1, 28, 379, 3304` |

On the matching pair, degree-`2` and degree-`4` monomials remain linearly
independent on `Z(q)`. The origin indicator enters the span at degree `4 = 2d`,
while the whole function space on `Z(q)` appears only at degree `5`. Low
origin degree is one extra function, not a collapse of the monomial rank.

Eight random degree-`2` polynomials at `N = 10` have `R_3 = D_3 = 176`. Seven
of them have `R_4 = 386`. One sample, `rand_d2_N10_s6`, has `R_4 = 374`.
Eight random degree-`2` samples at `N = 12` and four random degree-`3` samples
at `N = 14` have full column rank through degree `4`. The extremal pairs are
not rank-deficient relative to those samples at the degrees that decide a
logarithmic gap.

At `N = 27`, `|Z(e1+e2+e3)| = 33550336` and the degree-`3` monomials have
rank `3304 = D_3`. The zero set is large enough to keep every degree-`3`
monomial independent. That is the opposite of a super-logarithmic rank gap.

## Witnesses

The checker recomputes the classical pairs:

* `d = 1`, `N = 5`: `q` is the parity, `F` is the weight modulo `3`.
* `d = 2`, `N = 10`: the matching pair, with no common zero.
* `d = 3`, `N = 27`: `q = e1+e2+e3`, `F = 2 e2 + e3`. The same pair has a
  common zero at weight `28`.

These pairs have `d` on the order of `log N`. Any lower-bound method has to
leave them standing.

## Replay

```
python3 experiments/wave26f_rs_zq/verify.py
```

The checker compiles `verify_core.cpp`, recomputes the locked ranks, and prints
`VERIFIED 47/47`, `TAMPER_REJECTED`, `BBR_SANITY_OK`, and `B_SUM_GATE_OK`.

The rank and hybrid tables were produced by:

```
g++ -O3 -std=c++17 experiments/wave26f_rs_zq/rank_zq.cpp -o /tmp/rank_zq
/tmp/rank_zq small
/tmp/rank_zq n27
g++ -O3 -std=c++17 experiments/wave26f_rs_zq/hybrid_zq.cpp -o /tmp/hybrid_zq
/tmp/hybrid_zq
```

The `n27` run recorded here was stopped after the exact degree-`3` rank.
Rerunning it also starts the unfinished degree-`4` and random `N = 27` work.
