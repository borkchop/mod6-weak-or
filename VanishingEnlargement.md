# Enlarged vanishing sets

Let `P` be a separator of degree at most `K`, with `P(0) ≠ 0` and
`P = 0` on `Z(q) \ {0}`. If `q(a) = 1` and `P(a) ≠ 0`, the product
construction gives a separator of the normalized derivative `D_a q` of
degree at most `2K+1`. Hence every such `P` vanishes on

```
S = { a : q(a) = 1 and D_a q has no separator of degree ≤ 2K+1 }.
```

The same finite-difference identity used for zero cubes applies to any
vanishing set: `m` disjoint blocks whose nonempty subset sums all lie in
the vanishing set force degree at least `m`.

These two statements are Lean theorems in
`Mod6WeakOR/VanishingEnlargement.lean`:
`hard_shift_vanishes` and `disjoint_vanishing_subcube_degree_ge`.

## Gate

`experiments/vanishing_enlargement.py` computes `S` from exact origin
degrees. On `e1+e2+e3` and on the BBR binary half, for `N = 12..15`:

| N | K | hard weights | largest disjoint cube in `Z ∪ S` | needed for a kill |
|---:|---:|---|---:|---:|
| 12 | 3 | none | 3 | 4 |
| 13 | 3 | none | 3 | 4 |
| 14 | 3 | 3, 13 | 3 | 4 |
| 15 | 3 | 3, 13 | 3 | 4 |

The interpolator's separator vanishes on every hard weight, matching
`hard_shift_vanishes`. Adjoining `S` does not raise the disjoint-cube
dimension above the cube already present in `Z(q)`. The dimension stays
one short of `K+1`, so the enlarged set does not contradict degree `K`.

At these arities the BBR binary half, `q = 0` iff the weight is divisible
by `4`, coincides with `e1+e2+e3`.

Random degree `3,4,5` samples on `12` bits have `K = 6` and sampled
derivative origin degrees at most `7`, below the threshold `14`. In those
samples `S` is empty.

The remaining gap is a configuration inside `Z(q) \ {0} ∪ S` that forces
degree `K+1` even when no disjoint cube of that dimension is present.
