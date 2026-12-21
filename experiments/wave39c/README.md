# Wave 39C: generalized covering-pair search for lambda

## Verdict

No verified covering pair has `lambda > 2`.

The exact maximum found by this wave is

```
lambda = 4375/2188 = 1.99954296...
```

from the pure ternary alternating seed of binomial degree `2187`. The first
common zero is `4375`, and the strict threshold for `lambda > 2` at this degree
is first zero `4377`. The comparison `4375 > 2 * 2188` is false.

The standalone checker

```bash
python3 experiments/wave39c/verify.py
```

printed

```
VERIFIED
TAMPER_REJECTED
BEST_LAMBDA 4375/2188
LAMBDA_GT_2 no
```

Lean 4 was not started. The instruction was to formalize only a genuine
`lambda > 2` witness.

## Accounting

A univariate covering pair is a binary binomial expansion `g2` of degree `d2`
and a ternary binomial expansion `g3` of degree `d3`, both zero at weight `0`.
It covers through the first failure `Z`, so the covered positive weights are
`1 .. Z-1`. The ratio used throughout this repository is

```
lambda = Z / ((d2 + 1) * (d3 + 1)).
```

The matching-vector conversion recorded on `main` is `c = lambda / 4` in

```
M(m) = exp( (c - o(1)) (log m)^2 / log log m ).
```

Thus `lambda = 2` is the `c = 1/2` wall, and the Barrington-Beigel-Rudich
weak-OR degree remains `Theta(sqrt N)` unless a covering family pushes
`lambda` strictly above `2` and the same conversion applies.

PR #129 reported the degree-`243` seed `lambda = 487/244 = 1.995901...`.
The same seed family at degree `3^b` has first zero `2 * 3^b + 1`, so

```
lambda = (2 * 3^b + 1) / (3^b + 1) = 2 - 1/(3^b + 1).
```

The degree-`2187` instance is the largest member of that family checked here.
It is closer to `2` and still strictly below `2`.

## Search

`experiments/wave39c/cover_search.cpp` is compiled with
`g++ -O3 -march=native`. Evaluations use Lucas binomial coefficients, so the
first-failure tests are exact.

| Mode | What was searched | Result |
|---|---|---|
| census | Every ternary expansion of degree `<= 15`; joint pairs with `d2 <= 5`, `d3 <= 9`; alternating seeds through degree `2187`; every nonempty `S subset {1,2,3,4,5}` on those seeds | Best `4375/2188` |
| anneal | Simulated annealing, tabu flips, and restarts for ternary degrees up through `243`, plus joint binary helpers | `2928` restarts at each of degrees `27`, `81`, `243` never beat first zeros `55`, `163`, `487` |
| multi | `r = 2, 3` product-binomial coverings of weight-sum, including Vandermonde lifts of the univariate seeds and asymmetric binary helpers | Best recorded ratio `3/3` |
| pairs | Bit-parallel asymmetric families `(A, B)` in `(Z/6Z)^r` for `r = 1, 2, 3` and every nonempty `S` | Best stored family size `14` in dimension `3` |

Restricting the target set `S` cannot enlarge a covering range: every proper
subset of the nonzero residues is a stricter acceptance condition than
`S = {1,2,3,4,5}`. The census confirmed that no restricted `S` delayed the
first failure of the alternating seeds.

The `r = 2` Vandermonde lift of the degree-`9` seed still fails first at sum
`19`, matching the univariate seed. The product-binomial dimension is then
`binom(9+2, 2) = 55`, so the dimension-normalized ratio falls. The stored
multi witness is the small ratio `3/3`, which is the maximum among the
recorded multi candidates and is below `2`.

The set-pair search stores an asymmetric `S`-matching family of size `14` in
`(Z/6Z)^3` with `S = {1,2,3,4,5}`. A finite family in dimension `3` is not a
covering-pair witness for `lambda > 2`.

## Reduction check

The verifier rebuilds the Johnson-slice family of `QuotientMVLift` from the
degree-`9` seed on universe `12` and weight `4`. Every checked inner product
equals the CRT covering value, the diagonal products are `0`, and every
off-diagonal product among the checked slice vectors is nonzero. A one-step
tamper of the stored ternary coefficient is rejected.

## Replay

```bash
bash experiments/wave39c/run_all.sh
```

Each search mode is limited to `180` seconds, and the driver stops the whole
pipeline inside the `15` minute cap. The committed witness is
`data/wave39c_witness.json`.

## What this does not show

The searches are exhaustive only through the degrees listed above. They do
not prove that every larger degree has `lambda <= 2`. They do show that the
alternating seeds, the annealed neighborhoods, the joint binary helpers, the
restricted target sets, and the `r = 2, 3` sum-coverings examined here stay
at or below `4375/2188`.
