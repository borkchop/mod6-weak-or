# Wave 59C: non-Grolmusz S-separators and the `c > 1/2` lift

## Verdict

**PROMISING. Wall 2 stays open.** No verified construction in this wave has
matching-vector exponent `c > 1/2`, weak-OR degree `o(√N)`, or a certified
exponent above the repository value `c = 0.475`.

The search does find non-symmetric Boolean pairs whose monomial support is far
smaller than the symmetric Grolmusz expansion, and every stored pair lifts by
XOR linearization to a `Z/6Z` matching-vector family. Those finite families sit
below the standing size curve. Direct sum and product of the sparse seeds fail.
Layer separators of weight at most `5` are linear and only polynomially large.
Nothing in the checked range supplies a uniform lift past `c = 1/2`.

No Lean module is added.

## Two different polynomials

The literature uses the phrase `S`-decoding polynomial for a univariate
polynomial `P` with `P(1) = 1` and `P(γ^s) = 0` for `s ∈ S`. That polynomial
controls the query complexity of matching-vector PIR. Its sparsity does not
enter the family-size exponent `c`.

The polynomial that builds a matching-vector family is a multivariate
separator. Over `Z/6Z` it is the CRT combination

```
P = 3q + 4F (mod 6)
```

of a binary polynomial `q` and a ternary polynomial `F`. Dvir–Gopalan–Yekhanin,
Lemma 36, turns a polynomial matching family into vectors whose dimension is
the number of monomials that actually appear. Monomial support, not only total
degree, is therefore the dimension parameter.

The repository normalization is

```
|F| = exp( (c − o(1)) (log n)^2 / log log n ),    c = λ/4,
λ = (W+1) / ((d2+1)(d3+1)).
```

Wave 33B keeps the symmetric covering route at `λ < 2`, hence `c < 1/2`.
A sparse separator beats that ceiling only when its linearized dimension grows
slowly enough for the resulting family size.

## Liftability criteria

**Cube lift.** If `P(0) = 0` and `P(x) ≠ 0` for every nonzero Boolean `x`, then
`g_b(x) = P(b XOR x)` is a polynomial matching family of size `2^N`. The
dimension is the number of monomials that appear in some translate `g_b`.
XOR substitution can enlarge the raw support of `P`. The lift is valid exactly
when the pair is weak-OR. It pushes `c` above `1/2` only if the XOR dimension
`n(N)` satisfies

```
(log n(N))^2 / log log n(N) = o(N).
```

In particular every polynomial bound `n(N) = N^{O(1)}` would give `c → ∞`.
A dimension `exp(N^{1/2+ε})` sends the same statistic to `0`.

**Slice lift.** A layer separator vanishes on Boolean weight `w` and is nonzero
on every smaller weight, including the origin. Restricting it to `w`-sets gives
a family of size `C(h, w)` whose dimension is the support of the separator.
Fixed `w` makes `C(h, w)` polynomial in `h`, so `c = 0`. Growing `w` with
polynomially bounded support would beat `c = 1/2`. The symmetric separators of
binomial degree `d` expand to about `C(h, ≤ d)` monomials and recover the
classical dimension.

**Composition.** A gadget lifts asymptotically only when a composition multiplies
family size faster than it multiplies dimension. Direct sum adds residues and
can cancel. Product vanishes as soon as one block is at the origin. Tensoring
over `Z/6Z` preserves matching only when every product of admissible residues
is nonzero, which fails already for `2 · 3 ≡ 0`.

## Target A: minimum-support weak-OR pairs

Exact CP-SAT minimization of the union support, with no degree cap:

| `N` | min union | `#q` | `#F` | degree | XOR dimension | `M = 2^N` | symmetric expansion |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 4 | 3 | 4 | 1 | 5 | 16 | — |
| 5 | 5 | 5 | 5 | 1 | 6 | 32 | — |
| 6 | 7 | 7 | 7 | 2 | 8 | 64 | 21 |
| 7 | 9 | 8 | 8 | 4 | 23 | 128 | 28 |
| 8 | 11 | 10 | 11 | 3 | 18 | 256 | 36 |
| 9 | 13 | 12 | 13 | 3 | 17 | 512 | 129 |

The symmetric column expands the shortest stored binomial pair that covers
`N` bits. At `N = 6, 7, 8` that pair has degree `2`. At `N = 9` it has degree
`3`. Every exact optimum uses every linear monomial, which is forced: the
weight-1 point `e_i` sees only the linear monomial of coordinate `i`.

The XOR dimension depends on the optimal witness, not only on the union size.
Independent solves of the same minimum-union problem produced different
optimal supports and different XOR dimensions. The stored witness is the one
checked by the verifier.

For `N = 10` and `N = 11` the same model did not finish. Degree-capped runs
returned feasible pairs:

| `N` | degree cap | union | XOR dimension | `M` | status |
|---:|---:|---:|---:|---:|---|
| 10 | 4 | 22 | 33 | 1024 | feasible, not proved optimal |
| 11 | 4 | — | — | 2048 | no pair returned in the allotted search |
| 12 | 5 | — | — | 4096 | no pair of union at most 40 returned in the allotted search |

The `N = 9` family has size `512` in dimension `17`, against the standing size
`8,245` at dimension `17`. The `N = 10` family has size `1,024` in dimension
`33`. Both sizes lie below the standing curve near those dimensions. The finite
statistic `log(M) log(log n) / (log n)^2` equals about `0.71` on the `N = 10`
family. That number is a small-dimension statistic. It is not an estimate of
the asymptotic exponent, and it is not a proof that `c` exceeds `1/2`.

Canonical restriction `S = {1,3,4}` raises the support. The exact minima are
`14` at `N = 6` and `22` at `N = 7`. A feasible canonical pair at `N = 8` has
union `110`. Restricting the residue set does not improve the lift.

## Target B: layer separators and univariate decoders

A linear polynomial `P(x) = a + b · wt(x)` separates the layers below weight
`w` precisely when `b k ≢ 0 (mod 6)` for every `k = 1, …, w`. The choice
`b = 1` works for `w = 1, 3, 4, 5`, and `b = 2` works for `w = 2`. The
support is the constant plus the `h` linear monomials. The slice lift at
`h = 8` is stored for each of those weights.

For `w ≥ 6` every linear choice has `P(0) ≡ 0 (mod 6)`, because the value at
weight `0` equals the value at weight `w`. The first missing weight therefore
needs a nonlinear separator. At `h = 8`, `w = 6`, the search stored a
separator of union `21`, against the symmetric expansion
`1 + 8 + C(8, 2) = 37`. The slice lift has dimension `21` and size
`C(8, 6) = 28`. That is a finite sparsity gain at fixed weight, and fixed
weight gives polynomial family size.

Symmetric binomial separators, recomputed exhaustively, need degree `1` for
`w ≤ 5`, degree `2` for `6 ≤ w ≤ 8`, and degree `3` for `9 ≤ w ≤ 12`. Those
degrees match the known covering lengths `W(1) = 5`, `W(2) = 8`. Expanding
them on `h = 12` bits produces the classical monomial counts recorded in the
summary. Non-symmetric sparsity below that expansion was observed at
`w = 6`, `h = 8`. It was not turned into a growing-weight family.

Univariate `S`-decoding polynomials were searched exactly in `Q(ζ_6)`.
Several non-canonical sets admit sparsity `2` or `3`, below the trivial
`|S| + 1` cap. For the canonical set `{1,3,4}` the search found no
3-sparse decoder of degree at most `30`, so the certified upper bound remains
the trivial cap `4`. The 2025 Fourier-sparsity lower bound for that set is
`3`. This gap concerns PIR queries. It does not change `c`.

## Target C: composition

The linear pair on `5` bits is weak-OR. Two copies on disjoint blocks give:

| composition | result | common zero |
|---|---|---|
| direct sum | fails | stored in the summary |
| CRT product | fails | the origin of one block, point `1` |

The same cancellation and vanishing were the obstruction in Wave 52C. A
sparse seed that does not survive these two compositions does not define a
recursive family. No stored gadget has a composition whose dimension and
size certify `c > 1/2`.

## What would still cross the wall

1. A uniform weak-OR family whose XOR dimension satisfies
   `(log n)^2 / log log n = o(N)`.
2. A uniform layer separator of growing weight `w(h)` whose support grows
   slowly enough that `C(h, w)` beats the `c = 1/2` threshold in the
   linearized dimension.
3. A composition of small separators that multiplies size while the
   monomial support stays inside one of the two regimes above.

None of those three statements is proved by the finite tables in this wave.
The exact optima through `N = 9` show that non-Grolmusz support can be far
below the symmetric expansion. The feasible pairs at `N = 10` and `N = 11`
show that the cube lift continues to produce matching families. The missing
step is a uniform dimension bound.

## Replay

```bash
python3 experiments/wave59c/run_wave59c.py
python3 scripts/verify_wave59c.py
```

The driver writes `data/wave59c/summary.json` and
`data/wave59c/witnesses.json`. The verifier reloads those files, recomputes
every cube evaluation, rebuilds every XOR lift and every slice lift, rechecks
the linear layer controls and the two composition failures, and rejects a
tamper of each stored pair and family. It does not import the search modules.
It prints `VERIFIED` and `TAMPER_REJECTED`.
