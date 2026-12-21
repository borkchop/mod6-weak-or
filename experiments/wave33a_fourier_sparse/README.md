# Wave 33A: Fourier-F3 noise stability and r-sparse subspaces

This wave tested whether the mod-6 weak-OR arity can be pushed below the
base-2 Tardos–Barrington scale by any of the following:

* an `r`-sparse linear zero subspace of `Z(q)`, on which each ambient
  coordinate is an XOR of at most `r` basis bits, so a degree-`d` ternary
  partner restricts to `F_3`-degree at most `r d`;
* real or `F_3` Fourier rank, noise stability, and `Z(q)`-restricted walks
  of `1 - F^2`;
* the `F_3`-degree of the indicator `1_{Z(q)}` and the origin degree of
  `Z(q)`.

No bound `N ≤ C · α^d` with `α < 2` is proved. The computations and the
union-bound certificate below show that the proposed invariants do not
force such a bound.

## Degree lift

The multilinear `F_3`-degree of `r`-bit XOR is exactly `r`, for `r ≤ 6`.
Substituting an `r`-sparse basis into a degree-`d` polynomial therefore
gives `F_3`-degree at most `r d`. On that subspace, `1 - F^2` has degree
at most `2 r d`. The origin indicator on a `k`-dimensional Boolean cube
has `F_3`-degree `k`, so a weak-OR pair forces `k ≤ 2 r d`.

The contradiction needs a subspace of dimension strictly larger than
`2 r d`. An `r`-sparse subspace is in particular a linear subspace, so
its dimension is at most the largest linear zero subspace of `Z(q)`.

## Obstruction: some degree-d zero set has no subspace of dimension 2d+1

Let `d ≥ 3` and `N ≤ 2^d`. There exists `q ∈ F_2[x_1,…,x_N]` of degree at
most `d` with `q(0) = 0` such that `Z(q)` contains no linear subspace of
dimension `2d + 1`.

Proof. Degree is preserved by invertible linear substitutions over `F_2`,
so every `k`-dimensional subspace is equivalent to a coordinate subspace.
A degree-`≤ d` polynomial with zero constant term vanishes on a fixed
`k`-subspace with probability exactly `2^{-S}`, where
`S = ∑_{i=1}^{min(d,k)} binom(k, i)`. For `k = 2d + 1` one has
`S = 2^{2d} - 1`. The number of `k`-subspaces is the Gaussian binomial
`G(N, k) < 2^{k N}`. The crude inequality

```
(2d + 1) · 2^d < 2^{2d} - 1
```

holds for every `d ≥ 3`, because it holds at `d = 3` (`56 < 63`) and both
sides grow by a factor less than `4` and equal to `4` respectively. Hence
`G(N, 2d+1) < 2^S` whenever `N ≤ 2^d`, and the expected number of zero
subspaces of dimension `2d+1` is less than `1`. Some `q` has none.

For that `q`, every `r`-sparse zero subspace has dimension at most `2d`.
The threshold `2 r d` is at least `2d`, so the strict inequality required
by the degree test never holds. The same `q` therefore blocks every
`r ≥ 1`. In particular the method cannot prove `N < 2^d`, and it cannot
prove `N ≤ C · α^d` for any fixed `α < 2`.

The Tardos–Barrington block lemma is consistent with this count. Forcing
an `r = 1` zero subspace of dimension `2d + 1` by that lemma needs `N`
on the order of `4^d`, and the computed roots `N^{1/d}` stay between
`4.4` and `5.0` for `2 ≤ d ≤ 8`. At `N = 2^d` the lemma only guarantees
dimension about `d`, which is below `2d`.

An explicit witness is recorded for `d = 3`, `N = 8`. Its ANF is listed
in `engine.cpp`. The zero set has `120` points, and exhaustive search
finds maximum linear zero-subspace dimension `4`, which is at most
`2d = 6`. The same search gives `r = 1` dimension `3` and `r = 2`
dimension `4`.

Symmetric cubics are the opposite extreme. For `q = e_1 + e_2 + e_3`,
the zero weights are exactly the multiples of `4`, and disjoint
`4`-blocks give an `r = 1` subspace of dimension `⌊N/4⌋`. That dimension
exceeds `2d = 6` only for `N ≥ 28`. The known symmetric pair at `N = 27`
has block dimension `6`, equal to the threshold and not above it. A
method that fires only above the threshold therefore does not contradict
the known pair, and the symmetric family is not a universal obstruction
in the other direction: the union-bound polynomial is.

## Indicator degree, origin degree, and Fourier rank

On every structured family tested for `6 ≤ N ≤ 12` and `2 ≤ d ≤ 4`, and
on random samples, the `F_3`-degree of `1_{Z(q)}` is `N` or `N - 1`.
The product identity `(1 - F^2) · 1_{Z(q)} = δ_0` therefore yields only
`N ≤ 2d + deg(1_{Z(q)})`, which is vacuous once that degree is `N`.

The origin degree of `Z(q)` over `F_3` is often at most `2d` already for
`N ≤ 9`. A separator of degree `2d` is then not excluded by rank.

On the recorded weak-OR witnesses, `b = 1 - F^2` has `F_3`-degree `2d`
and real Fourier degree `N`. Real hypercontractivity and real noise
stability therefore see a full-degree function, not a degree-`2d`
function. The `F_3` Walsh rank of `b` is a positive fraction of `2^N`:

| pair | `N` | `d` | `F_3` degree of `b` | real degree of `b` | `R_3(b)` | `Stab_{1/2}(b)` |
|---|---:|---:|---:|---:|---:|---:|
| two-block | 10 | 2 | 4 | 10 | 256 | 0.164 |
| symmetric | 12 | 3 | 6 | 12 | 1949 | 0.289 |
| symmetric | 16 | 3 | 6 | 16 | 8689 | 0.400 |
| symmetric | 16 | 4 | 8 | 16 | 25927 | 0.400 |

None of these ranks is bounded by `α^d` with `α < 2`. The `Z(q)`-restricted
walk stays inside `Z(q)` with frequency near `1/2` on the symmetric
witnesses, and the walk correlation of `F` does not produce a degree
lower bound stronger than the existing separator bound.

## Replay

```
bash experiments/wave33a_fourier_sparse/run_all.sh
```

The engine writes `results.txt`. Both verifiers print `VERIFIED` and
`TAMPER_REJECTED`. The Python verifier also prints
`BASE_STILL_EXPONENTIAL`.

No Lean file is added. The wave does not prove an asymptotic bound with
base strictly less than `2`, and it does not prove `d = ω(log N)`.
