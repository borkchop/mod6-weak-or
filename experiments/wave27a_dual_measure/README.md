# Wave 27A: F3 dual measures and the character Gram system

**Verdict.** The unrestricted mod-6 weak-OR lower bound is still the
Tardos–Barrington bound `Ω(log N)`. This wave does **not** prove
`ω(log N)`. No Lean file was added: a gap-free universal bound was not
obtained.

The dual-measure criterion itself is sound, and the experiments compute
it exactly on small cubes. The proposed construction — derivative slices
plus the character Gram equation `G^{(α)} c = e_empty` — does not produce
those duals, and no non-circular cutoff `K ≥ f(N, d)` with
`f(N, Θ(log N)) = ω(log N)` was derived from `deg(q) = d`.

## Criterion, with the squaring correction

Let `q` be a binary polynomial with `q(0) = 0`, and let
`Z(q) = {x : q(x) = 0}`. An `F_3` measure `μ` supported on `Z(q)` is a
dual certificate through cutoff `K` when

* `μ(0) ≠ 0`, and
* every monomial moment of degree `≤ K` vanishes,
  `∑_{x ∈ Z(q)} μ(x) ∏_{i ∈ S} x_i = 0` in `F_3` for all `|S| ≤ K`.

Such a measure excludes every origin separator of degree `≤ K`. The
separator is a polynomial equal to `1` at the origin and `0` on the other
zeros. Its weighted sum is `μ(0)` by the support condition, and `0` by
the moment condition.

A weak-OR partner `F` of degree `b` produces the separator `1 - F^2` of
degree at most `2b`. On Boolean inputs `F(x)^2 ∈ {0, 1}`, and the
partner condition says `F(x) ≠ 0` on `Z(q) \ {0}`, so `1 - F^2` equals
`1` at the origin and `0` on the other zeros. Therefore a dual through
cutoff `K` forces `2b > K`, i.e. `b > K/2`. The uncorrected claim that
the same dual kills partners of degree `≤ K` is false: the object that
must be killed is the squared separator.

Character moments and monomial moments define the same cutoff. Over
`F_3`, the Boolean character is
`χ_S(x) = ∏_{i ∈ S} (1 + x_i)`, because `1 + x_i` equals `1` or `2`
according to the bit. The change of basis between `{χ_S : |S| ≤ K}` and
the monomials of degree `≤ K` is triangular, so the two moment systems
are equivalent.

## What the Gram equation computes

The character Gram used here is

```
G_{S,T} = ∑_{x ∈ Z(q)} χ_S(x) χ_T(x)    in F_3,
```

with rows and columns indexed by masks of weight `≤ K`. The twisted
matrix `G^{(α)}` inserts the sign `χ_α`.

`G c = e_empty` asks for a degree-`≤ K` combination `f` of characters
whose measure `μ = 1_{Z(q)} · f` has character moments equal to
`e_empty`: the constant moment is `1` and the other moments through
weight `K` vanish. A dual certificate needs every moment through weight
`K` to vanish, including the constant moment, together with `μ(0) ≠ 0`.
The two right-hand sides are different. On every instance checked below,
the measure read off from a solvable `G c = e_empty` failed the
monomial-moment test.

The homogeneous variant — `μ` again of the form `1_{Z(q)} · f` with
`deg f ≤ K`, but with all moments required to vanish — is a genuine
special case of the dual criterion. It is incomplete. For the parity
zero set at `N = 5`, an unrestricted dual exists through cutoff `1`,
while the degree-`≤ 1` character span contains no such measure: the Gram
matrix at `K = 1` has full rank `6`.

The complete test is the unrestricted dual, equivalently the evaluation
rank of the monomials on `Z(q)`. That is the origin degree reported
below. A dual through cutoff `K` exists if and only if the origin degree
is strictly larger than `K`.

## BBR sanity gates

A universal claim `o(Z(q)) ≥ f(N, d)` for every binary `q` of degree at
most `d` with `q(0) = 0` has to sit below every explicit zero set.

| gate | polynomial | origin degree | cap used |
|---|---|---:|---|
| `d = 1`, `N = 5` | parity | `2` | `f(5, 1) ≤ 2` |
| `d = 2`, `N = 10` | `e_1 + e_2` | `4` | `f(10, 2) ≤ 4` |
| `d = 3`, `N = 27` | `e_1 + e_2 + e_3` | `6` | `f(27, 3) ≤ 6` |

The `N = 5` pair is parity against weight modulo `3`. The ternary
partner has degree `1`, and `1 - F^2` has degree `2`, matching the
origin degree. The `N = 27` separator is `1 - (e_2 + 2 e_3)^2`. It was
checked on every weight divisible by `4`. Six disjoint 4-blocks give a
coordinate 6-cube inside the zero set, so the origin degree is exactly
`6 = 2d`.

The asymptotic gate is the same comparison at the Barrington–Beigel–Rudich
scale. Valid pairs exist with `N = Θ(d^2)` and partner degree `d`, so
the origin degree of that binary half is at most `2d`. Any candidate
`f(N, d)` must satisfy `f(Θ(d^2), d) ≤ 2d`. A bound such as
`f(N, d) = c log N` passes this test. A bound that grows like a positive
power of `N` does not.

These gates are necessary. Passing them does not prove a lower bound.

## Exact tables

`engine.cpp` computes the origin degree by `F_3` elimination, extracts an
unrestricted dual at cutoff `origin - 1`, and checks every moment.
`verify.py` recomputes the `N = 5`, `N = 10` and `N = 12` origin degrees
by a separate elimination and checks the `N = 27` separator.

Random samples, dense coefficients through degree `d`:

| `N` | `d` | samples | min `o` | max `o` | unrestricted dual at `K = d` | `G c = e_empty` solvable | Gram measure passes moments | homogeneous span dual |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 3 | 40 | 4 | 4 | 100% | 82.5% | 0% | 30.0% |
| 10 | 2 | 80 | 5 | 6 | 100% | 76.3% | 0% | 48.8% |
| 10 | 3 | 24 | 5 | 5 | 100% | 70.8% | 0% | 20.8% |
| 12 | 3 | 16 | 6 | 6 | 100% | 87.5% | 0% | 12.5% |

The unrestricted survival rate at cutoff `K = d` is `100%` on these
random samples, because the origin degree sits near `N/2`. That rate is
not a lower-bound signal. Random polynomials are the easy side: their
zero sets are expensive to separate. The lower bound is controlled by
the cheapest zero sets of degree `d`.

The `40.6%` figure is not reproduced as a stable survival rate of a
verified dual. The nearest measured rate is the homogeneous span-dual
rate `48.8%` at `N = 10`, `d = 2`. Those measures are a strict subclass
of the duals, and the rate falls to `12.5%` at `N = 12`, `d = 3`.
Solvability of `G c = e_empty` stayed between `70%` and `88%`, and none
of those solutions passed the moment check.

Extremal layers:

| family | `N` | degree of `q` | origin degree |
|---|---:|---:|---:|
| parity | 5 | 1 | 2 |
| parity | 10 | 1 | 5 |
| `e_1+e_2` | 10 | 2 | 4 |
| five disjoint products | 10 | 2 | 5 |
| `e_1+e_2+e_3` | 8 | 3 | 2 |
| `e_1+e_2+e_3` | 12 | 3 | 3 |
| `e_1+e_2+e_3` | 27 | 3 | 6 |
| weight divisible by 8 | 9..15 | 7 | 1 |
| weight divisible by 8 | 16 | 7 | 2 |

For `9 ≤ N ≤ 15` the degree-1 polynomial `1 + ∑_i x_i` separates the
multiples of `8`: the only nonzero multiple in range is weight `8`, and
`8 ≡ 2 (mod 3)`. Weight `16` breaks that identity, and at `N = 16` the
origin degree is `2`. A thin high-degree zero set can have origin degree
far below `log N`. The degree hypothesis is essential.

## Derivative slices

On `e_1+e_2+e_3` at `N = 8`, the base origin degree is `2`. Every
weight-1 shift has derivative origin degree `5`, and every weight-2
shift checked has derivative origin degree `4`. The slices are harder
than the base zero set. A dual measure on a derivative zero set is
supported on `Z(D_a q)`, which is not a subset of `Z(q)`. No
moment-preserving pushforward from those slices to `Z(q)` was obtained.

The known separator transfer runs in the opposite direction: a
degree-`K` separator of `Z(q)` produces a separator of a derivative only
after a product of degree `2K+1`, and only on shifts where the separator
is nonzero. Using that transfer to lower-bound the base origin degree
assumes the separator whose non-existence is the goal. That step is
circular, and it was not used.

## Why the analytic step does not close

The cutoff that would beat `Ω(log N)` has to be universal in `q`. For
every `C`, if `d ≤ C log N` and `N` is large, every degree-`d` binary
zero set needs origin degree `ω(log N)`, in fact larger than `2d`, so
that no partner of degree `d` survives.

Three gaps remain.

1. The Gram solve `G^{(α)} c = e_empty` does not output a dual
   certificate. The verified duals in the tables come from the
   unrestricted moment system, whose solvability is exactly the origin
   degree. Computing that degree on small cubes does not give a formula
   in `N` and `d`.
2. Derivative origin degrees are larger on the slices that were
   measured, and they do not transfer back to `Z(q)` without a
   circular separator hypothesis.
3. The extremal values `o = 2, 4, 6` at the three named gates, and the
   cubic-layer values `o = 2` at `N = 8` and `o = 3` at `N = 12`, are compatible
   with an `Ω(log N)` theory and with an `ω(log N)` theory. They do not
   decide the growth. The BBR scale `N = Θ(d^2)` forces any proof to
   use `d = o(√N)` in an essential way, and the counting bound
   `∑_{j ≤ K} binom(N, j) ≥ |Z(q)|` cannot force `K = ω(log N)`,
   because a typical zero set has size about `2^{N-1}`.

No candidate `f(N, d)` was derived that both respects the three gates
and tends to infinity faster than `log N` along `d = Θ(log N)`.

## Reproduction

```
g++ -O3 -std=c++17 -o engine engine.cpp
./engine sanity
./engine ksweep 5 parity 0 1
./engine prand 10 2 80
python3 verify.py
python3 run.py
```

`run.py` writes `results.txt`. The engine caps dense elimination at
4500 monomials, which covers the exact origin degrees quoted for
`N ≤ 12`. The `N = 16` mod-8 degree was checked by a separate
elimination at cutoffs `1` and `2`. The `N = 27` value uses the explicit
separator and the 6-cube, not a 27-variable elimination.
