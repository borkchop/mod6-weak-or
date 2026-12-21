# Active-shift reduction and the one-step derivative gap

The normalized derivative of a binary cubic is
`Q_a(x) = q(x+a) + q(x) + q(a)`. Origin degree is the least degree of a
ternary separator of the zero set. All numerical claims below were checked
by exhaustive dual and separator certificates.

## What is proved in Lean

`Mod6WeakOR/ActiveShiftReduction.lean` records the exact reduction.

* An origin separator `P` of degree `K` can be nonzero only at the origin
  and at positive points of `q`.
* If `a ≠ 0` and `P(a) ≠ 0`, then necessarily `q(a) = 1`, and
  `G_a(x) = P(x) P(x+a) (1 - x_i)` is a separator of `Z(Q_a)` of degree
  at most `2K+1`.
* The degree-`2K` product `P(x) P(x+a)` takes the same nonzero value
  `P(a)` at both `0` and `a`. Since `Q_a(a) = 0`, that product is never
  a separator of the derivative.
* Consequently, if `o(Z(Q_a)) > 2K+1`, every degree-`K` origin separator
  of `q` vanishes at `a`.
* Reed–Muller supplies at least `2^{N-K}` support points of `P`, and every
  support point other than the origin is a reducing shift.
* Polar rank is even, so rank at least five is rank at least six.
* For `N ≥ 26`, origin degree less than `N/4` forces a positive derivative
  of rank at least six. Rank at most four remains excluded by
  `rank_four_origin`.

The hypothesis `P(a) ≠ 0` cannot be dropped, and the shifts cannot be
averaged uniformly.

## False conjectures

**Uniform inequality.** `o(Z(Q_a)) ≤ 2 o(Z(q)) + 1` fails for individual
positive shifts. On four bits the exhaustive census finds 80 such
failures. The symmetric cubic `e1+e2+e3` on six bits has origin degree 1
and a weight-one derivative of origin degree 4.

**High rank implies large derivative origin degree.** This is false, and
the inequality runs the other way on the symmetric boundary. At `N = 27`,
`q = e1+e2+e3` and `b = 2e2+e3` form a weak-OR pair. The separator
`P = 1 - b²` has degree 6, so `o(Z(q)) ≤ 6`. The same vanishing pattern
holds for the partner `e2+2e3`. Positive shifts split by parity of weight:

| weight | count | polar rank | `P(a)` | `o(Z(Q_a))` |
|---|---:|---:|---:|---:|
| odd | 67,108,864 | 26 | — | — |
| even and positive | 33,558,528 | 2 | — | — |
| 1 | 27 | 26 | 1 | 9 exactly |
| 2 | 351 | 2 | 0 | 13 exactly |

The rank-26 weight-one derivative meets the quadratic floor
`o ≥ ⌊27/3⌋ = 9`. The rank-two weight-two derivative has origin degree
13, four larger, and the degree-six separator vanishes on it.

**General improvement from `2K+1` to `2K`.** This is false even under
`P(a) ≠ 0`. An earlier version of this note cited the weight-one shift of
`e1+e2+e3` on eight bits. That shift is **not** reducing: every degree-2
separator vanishes at weights 1 and 7. The genuine reducing shifts there have
origin degree `4 = 2K`. A verified witness is `e1+e2+e3` on **eleven** bits.
There `o(Z(q)) = 2` exactly, the reducing shifts are the weights 3, 6 and 9,
and every one of them has `o(Z(Q_a)) = 5 = 2K+1`. So no reduction that outputs
degree `2K` holds for every reducing shift. See
[wave 46](experiments/wave46_origin/README.md) and
`scripts/verify_descent_tight.py 11 2 1,2,3`.

## The live one-step gap

At `N = 27` one has `K ≤ 6`, hence `2K+1 = 13`. Reduction on a shift
with `P(a) ≠ 0` only forces `o(Z(Q_a)) ≤ 13`. A contradiction would need
origin degree at least 14. The reducing weight-one shift has origin
degree 9. The shifts of origin degree 13 are invisible to this separator.

At `N = 28` the same family already has origin degree at least 7 by
`e1e2e3_originDegree_ge_seven`, so it has no degree-six origin separator.
The weight-two derivative has origin degree 14 exactly, and `14 > 2·6+1`.
The remaining unrestricted problem is to decide whether a cheap separator
of an arbitrary cubic can vanish on every shift whose derivative origin
degree exceeds `2K+1`. The overlapping vanishing criterion for
`F₃` separators is `hard_shift_vanishes`.

## Sharp next step

Two statements would close the symmetric one-step gap, and both remain
open as Lean theorems:

1. A checkable extra hypothesis under which the reducing separator of
   `Q_a` has degree `2K` rather than `2K+1`. The eight-bit symmetric
   cubic shows that `P(a) ≠ 0` alone is not enough.
2. A proof that a degree-six separator on 28 variables cannot vanish on
   every shift with derivative origin degree at least 14. The symmetric
   weight-two derivatives supply the target value 14; they do not by
   themselves constrain an arbitrary cubic.

## Reproduction

```sh
g++ -O3 -std=c++17 experiments/verify_sym_gap.cpp -o /tmp/verify_sym_gap
/tmp/verify_sym_gap 27
/tmp/verify_sym_gap 28
python3 experiments/verify_sym_gap.py
g++ -O3 -std=c++17 experiments/e123_weight_exact.cpp -o /tmp/e123_weight_exact
/tmp/e123_weight_exact 8 12
g++ -O3 -std=c++17 experiments/deriv_origin.cpp -o /tmp/deriv_origin
/tmp/deriv_origin n4
```

`verify_sym_gap` builds invariant duals and separators, then checks every
moment through the claimed dual degree by a zeta transform on the full
cube, and checks the separator on every nonzero derivative zero.
`verify_sym_gap.py` recomputes the same ranks, partner values and
invariant origin-degree bounds in Python.
