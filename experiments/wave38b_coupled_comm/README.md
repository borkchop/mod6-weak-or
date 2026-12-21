# Wave 38B: coupled `(q, F)` communication and rank invariants

This experiment partitions the `N` Boolean variables and treats

```
M2[x, y] = q(x, y)  in F2
M3[x, y] = P(x, y) = 1 - F(x, y)^2  in F3
```

as a coupled pair of communication matrices. The weak-OR hypothesis is
the intersection condition `Z(q) ∩ Z(F) = {0}`, equivalently
`P` vanishes on `Z(q) \ {0}` and `P(0) = 1`.

The audit asks whether any of the following invariants yields a universal
bound `N ≤ C · α^d` with `α < 2`, or `d = ω(log N)`:

* joint `(F2, F3)` fooling sets
* rectangle-cover discrepancy of `q`
* the real rank of the `Z/6Z` lift and the Hadamard rank of the lifts
* `F2` rank, sign-rank upper bound, and zero-fill rank of `M2` on `Z(P)`

The standing universal ceiling on `main` remains the flat-weight bound
with leading term `(4/3) d 2^d`. Its base is still `2`.

## Verdict

No tested invariant produces `α < 2`. On the Muse witnesses the measured
quantities stay strictly below `N`:

| witness | `d` | `N` | max `rank_F2(q)` | max `rank_F3(P)` | max joint fooling | max rectangle cover | max `Z/6Z` rank |
|---|---:|---:|---:|---:|---:|---:|---:|
| linear parity | 1 | 5 | 2 | 3 | 2 | 2 | 2 |
| two-block | 2 | 10 | 2 | 3 | 5 | 2 | 5 |
| `e1+e2+e3`, `F = e2+2e3` | 3 | 27 | 4 | 7 | — | — | 13 |
| `e1+e2+e3+e4`, `F = e2+e3+e4` | 4 | 36 | 5 | 9 | — | — | 19 |

The `N = 27` and `N = 36` rows use the weight Hankel compression, which
is exact for these symmetric pairs: equal-weight rows and columns are
identical, so the Hankel rank equals the communication rank. Every cut
`k + (N-k)` was scanned.

A quantity that stays below `N` on a genuine weak-OR pair cannot be a
lower bound for `N`. The degree rank caps are universal, but on a
balanced cut they are far larger than the witness ranks, and they do not
imply a base smaller than `2`.

## Muse gates

* Gate A. The degree-1 pair at `N = 5` is weak-OR, and `5 ≤ 6·1+1`.
  Its coupled ranks are `2` and `3`.
* Gate B. The pairs at `(d, N) = (2, 10)`, `(3, 27)`, `(4, 36)` are
  weak-OR. The separator `P = 1-F^2` has degree at most `2d`, so
  `K ≤ 2d`. The same symmetric formulae fail at weights `28` and `37`.
* Gate C. Sixteen random degree-`d` polynomials, `d = 2,3,4` and
  `N = 8,9,10`, still admit an `F3` origin separator of degree `2d`.
  A random cubic at `N = 10` has balanced `F2` rank `12`, so a `q`-alone
  ceiling `rank ≤ 2d` would kill a polynomial that the separator test
  still accepts.

## The `q`-alone overlap route

The constants

```
B_t = (2t)^{2t} / (2t-1)^{2t-1}
```

are recorded for `t = 1..6`. They are the union-bound thresholds of the
`q`-alone overlap argument. That argument does not use `P`. Two random
quadratics at `N = 9` have the same zero count `240`, but only one of
them admits a degree-`4` separator. Zero-set statistics of `q` alone
therefore do not locate the coupled threshold.

## Replay

```
bash experiments/wave38b_coupled_comm/run_all.sh
```

The Python verifier is standalone. It prints `VERIFIED`,
`TAMPER_REJECTED`, `MUSE_3_GATES_OK`, `Q_ALONE_DEAD`, and
`BASE_CRUSHED no`.

No Lean module is added. The computation does not prove a new universal
bound.
