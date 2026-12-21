# Wave 38D: coupled Hilbert functions and Macaulay growth

This wave asks whether the Hilbert function of the coupled ideal forces a
mod-6 weak-OR ceiling `N ≤ C α^d` with `α < 2`. It does not. The standing
universal ceiling remains the flat-weight bound with leading term
`(4/3) d 2^d`.

## Coupled zero sets

For a weak-OR pair `(q, F)` the CRT pair with common zero set exactly `{0}`
is `(q mod 2, F mod 3)`. The separator `1 - F^2` is `1` at the origin and
`0` on `Z(q) \ {0}`, so

```
Z(q) ∩ Z(1 - F^2) = Z(q) \ {0}.
```

The same count is the zero set of the lift `3q + 4(1 - F^2)` in `Z/6Z`.
The lift `3q + 4F` vanishes only at the origin. On the two-block witness at
`N = 10`, `|Z(q)| = 256`, the common zeros of `(q, F)` number `1`, and the
common zeros of `(q, 1 - F^2)` number `255`.

The Hilbert function of a single point is `1` in every degree. That
function does not depend on `N` or `d`, so it cannot force degree growth.

## Hilbert saturation is not origin degree

Write `o(Z(q))` for the least `F_3` degree of a function that is `1` at the
origin and `0` on the other zeros of `q`. Write `sat_3` for the least `K`
such that degree-`≤ K` monomials span every `F_3`-function on `Z(q)`.

| instance | `o` | `sat_3` | `2d` |
|---|---:|---:|---:|
| parity, `N = 5`, `d = 1` | 2 | 2 | 2 |
| two-block, `N = 10`, `d = 2` | 4 | 4 | 4 |
| `e_1+e_2+e_3`, `N = 8` | 2 | 4 | 6 |
| `e_1+e_2+e_3`, `N = 12` | 3 | 5 | 6 |

On the cubic seed the origin indicator enters the low-degree span before
the coordinate ring of `Z(q)` is spanned. A lower bound on the saturation
degree is therefore not a lower bound on the separator degree.

The same gap is forced by dimension at the standing witnesses. For
`q = e_1+e_2+e_3` at `N = 27`,

```
|Z(q)| = 33550336 > binom_sum(27, 6) = 397594,
```

so every set of that size has `F_3` saturation degree at least `12`, while
the partner `F = e_2 + 2 e_3` gives a separator of degree at most `6`. At
`N = 36` and `d = 4` the saturation lower bound is `18`, against separator
degree at most `8`. An argument that replaced origin degree by Hilbert
saturation, Castelnuovo–Mumford regularity, or footprint degree would
contradict these explicit separators.

## Macaulay, Kruskal–Katona, and restriction

The graded `F_2` and `F_3` Hilbert functions of `Z(q)` on the scanned
witnesses satisfy the square-free Macaulay upper bounds, and the
coordinate-face Hilbert functions stay below the ambient Hilbert function.
Those inequalities are consistency checks. They hold on pairs whose
separator degree is already at most `2d`, so they do not exclude the
witnesses and do not improve the base `2`.

The annihilator of `δ_0 = ∏ (1 - x_i)` in the full Boolean ring is the
maximal ideal at the origin, generated in degree `1`, independently of
`(q, F)`.

## Gates

- Gate A: parity with partner `∑ x_i` is weak-OR at `N = 5` and fails at
  `N = 6`. The length `5` is within `6d + 1 = 7`.
- Gate B: the pairs at `N = 10, 27, 36` have separator degree at most
  `2d`. The two-block pair has unrestricted origin degree `4`.
- Gate C: one random cubic at `N = 12` has origin degree `6`, against `3`
  for `e_1+e_2+e_3`. The universal minimum is controlled by the structured
  seed, not by the random sample.

## Replay

```
bash experiments/wave38d_coupled_hilbert/run_all.sh
```

The independent verifier recomputes the checks and prints `VERIFIED`,
`TAMPER_REJECTED`, `BBR_SANITY_OK`, `MUSE_3_GATES_OK`, and
`BASE_CRUSHED no`.

No Lean module is added. No bound `N ≤ C α^d` with `α < 2` is claimed, and
`d = ω(log N)` is not claimed.
