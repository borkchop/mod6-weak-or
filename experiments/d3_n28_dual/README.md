# Concrete `d = 3`, `N = 28` cubics: duals and derivative origin degrees

Convention: `q(0) = 0`, matching `Mod6WeakOR.Basic` and `OriginSeparator`.
A dual certificate through degree `k` is an `F_3` measure with `μ(0) ≠ 0`,
support in `Z(q)`, and vanishing moments on every monomial of degree `≤ k`.
At `N = 28` and `k = 6` that is all `499178` monomials.

A missing sparse dual is `UNKNOWN`, never an anomaly. An anomaly claim
requires an explicit degree-`≤ 6` separator, checked on the whole zero set,
plus rejection of a tampered witness.

Polar rank `≥ 5` is not a contradiction. The valid `N = 27` pair
`q = e_1+e_2+e_3`, `b = e_2+2e_3` has positive shifts of polar rank `26`
and of polar rank `2`.

## Polar ranks of `q = e_1+e_2+e_3`

`q(x) = 0` iff `|x| ≡ 0 (mod 4)`. Polar rank depends only on `|a|`.

| `N` | positive shifts of rank 26 | positive shifts of rank 2 |
|---:|---:|---:|
| 27 | 67108864 | 33558528 |
| 28 | 134217728 | 67117056 |

At `N = 27`, `|a| = 1` has rank 26 and `P(a) = 1`, while `|a| = 2` has
rank 2 and `P(a) = 0`, for `P = 1 - b^2`.

## Two different origin degrees

Write `D_a q(x) = q(x+a) + q(x) + q(a)`.

The zero set of `D_a q` for this symmetric cubic is invariant under
`S_A × S_B`. Searching only polynomials invariant under that group gives
one number. The unrestricted origin degree can be strictly smaller,
because `|S_A × S_B|` is divisible by 3, so averaging a separator over
the group is not available over `F_3`.

The invariant computation reproduces the figures 9 and 13:

| `N` | `|a|` | invariant degree of `Z(D_a q)` |
|---:|---:|---:|
| 27 | 1 | 9 |
| 27 | 2 | 13 |

Those invariant degrees are upper bounds on the unrestricted origin
degree. They are not the unrestricted values.

Unrestricted origin degrees, computed by full `F_3` elimination on the
derivative zero set and checked by an independent separator solve:

| `N` | `|a| = 1` | `|a| = 2` |
|---:|---:|---:|
| 12 | 6 | 6 |
| 13 | 6 | 6 |
| 14 | 6 | 7 |

At `N = 12`, `|a| = 9`, the unrestricted degree is 6, while the invariant
degree is 12. The degree-6 separator was re-evaluated on all 1984 zeros:
`P(0) = 1` and 0 violations.

So the active-shift reduction of degree `2K+1` cannot be tested against
the invariant figures 9 and 13 as if they were unrestricted origin
degrees. For `K = 6`, `2K+1 = 13` and `2K = 12`. Improving the reduction
from `2K+1` to `2K` is a separate question, and it is not settled by the
invariant computation.

## Exact kill of `q = e_1+e_2+e_3` at `N = 28`

Seven disjoint 4-blocks span a 7-cube inside `Z(q)`. The alternating
weights `(-1)^{|T|}` on the 128 subset sums are a dual certificate
through degree 6.

- support 128
- all 499178 moments vanish
- tampered witness rejected
- independent checker: `verify.py`

Lean, in `Mod6WeakOR/E123N28.lean`:

- `e1e2e3_separator_degree_ge_seven`
- `e1e2e3_originDegree_ge_seven`
- `e1e2e3_originDegree_gt_six`
- `e1e2e3_certificate28`

The invariant search finds a symmetric separator of degree 6 at `N = 27`
and none of degree `≤ 6` at `N = 28`. At `N = 28` the same search finds a
symmetric separator of degree 7. Combined with the Lean lower bound, this
computational upper bound gives unrestricted origin degree 7 for
`e_1+e_2+e_3` at `N = 28`. The Lean theorem itself is only the lower
bound and the resulting dual existence.

## Other concrete families at `N = 28`

| family | result |
|---|---|
| `e_1+e_2+e_3` | KILL, 7-cube dual, Lean |
| `e_2+e_3` (linear part dropped) | KILL, same 7-cube still lies in `Z(q)` |
| flip one linear, quadratic, or cubic coefficient of `e_1+e_2+e_3` | 7-cube leaves `Z(q)`; status `UNKNOWN` |
| XOR of 9 triples | polar ranks 16 and 18 on the sample; origin degree 18 is the earlier glued-origin computation, not re-proved here |
| `x_0` times a matching quadratic | sample polar rank 26; status `UNKNOWN` |
| AND of 9 triples, one unused bit | sample polar ranks 14..18; status `UNKNOWN` |

No degree-`≤ 6` separator was produced for any `UNKNOWN` family, so none
of them is claimed as an anomaly.

## Replay

```sh
gcc -O3 -std=c11 -o bisym bisym.c
gcc -O3 -std=c11 -o full_o full_o.c
gcc -O3 -std=c11 -o solve_sep solve_sep.c
./bisym e123 27
./bisym e123 28
./full_o 14 1
./full_o 14 2
./solve_sep 12 9 6
python3 -B dual_e123.py
python3 -B verify.py artifacts/e123_28.q artifacts/e123_28.dual
python3 -B perturb.py
python3 -B check_bisym.py
```

`bisym` reports the invariant degree. `full_o` and `solve_sep` report the
unrestricted degree, and only for `N ≤ 14`.
