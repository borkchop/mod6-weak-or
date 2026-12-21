# Wave 33C: inductive Hilbert / moment dual, branching factor

This wave tested whether an inductive algebraic, LP, or moment-matrix
certificate over `F_2 × F_3` can replace the Tardos–Barrington / design
branching factor `2` by a constant `α < 2`.

Replay:

```
bash experiments/wave33c_hilbert_dual/run_all.sh
```

The verifier prints `VERIFIED`, `TAMPER_REJECTED`, and `BASE_STILL_2`.
No Lean module is added: the computations give an obstruction, not an
`α < 2` theorem.

## Why the present induction pays factor 2

`Design.separator_bound` isolates the origin on `Z(q)` by a degree-`k`
separator `P`. A direction `a` with `P(a) ≠ 0` produces the product
`P(x) P(x+a)`, of degree at most `2k`, which isolates the complemented
derivative of degree `deg(q) - 1`. Iterating `r = deg(q)` times multiplies
the separator budget by `2^r`. For a weak-OR partner of degree `d` one has
`k ≤ 2d`, hence the Wave 24 ceilings `N ≤ d · (2^{d+1} + 1)` and
`N ≤ (4/3) d · 2^d`. Both remain base `2`.

A branching factor `α < 2` would follow if every degree-`r` zero set
admitted a descent direction whose derivative origin degree was at most
`α` times the original origin degree, or if a dual measure split across a
coordinate cut with `L1` branching strictly below `2`.

## Exact obstruction

The descent ratio equals `2` on explicit instances, including a degree-2
instance.

Let `q = e_2` on `N = 8` variables. Then `|Z(q)| = 136` and the `F_3`
origin degree is exactly `2`. There are `120` directions with `q(a) ≠ 0`.
Every origin separator vanishes on `Z(q) \ {0}`, so every admissible
descent direction is one of these `120`. For each of them the complemented
derivative, restricted to a coordinate face through the origin, has origin
degree at least `4`. The minimum is exactly `4`. Therefore

```
min_{a : q(a) ≠ 0} o(derivative_a)  =  2 · o(Z(q)).
```

The same identity holds for parity on `N = 7`: origin degree `3`, and
every odd direction has derivative origin degree `6`.

On the `e_2` instance a degree-2 separator exists, the product
`P(x) P(x+a)` isolates the derivative, and the translate sum
`P(x) + P(x+a)` does not. Over `F_3` the sum is not a substitute for the
product: the derivative zero set contains points at which exactly one of
`q(x)`, `q(x+a)` vanishes, and `P` is controlled only on `Z(q)`.

The same factor appears in the coupled partner. On the two-block witness
at `N = 10`, the partner `F = w_A^2 + w_B^2` has degree `2`, while
`F(x) F(x + e_i)` has degree `4`. The conditions `F(x) ≠ 0` and
`F(x+v) ≠ 0` are detected over `F_3` by a quadratic test, and the coupled
product doubles the degree.

## Dual measures and Hilbert functions

An `F_3` dual for degree `o(Z(q)) - 1` exists on each checked instance.
Support splitting across a coordinate face is not a positive mass, so it
does not by itself give a branching factor. The real relaxation does.
For parity on `N = 8`, a real dual through degree `3` has equal `L1` mass
on the two faces of one coordinate, so the `L1` branching factor is `2`.

Hilbert ranks on these zero sets saturate near the origin degree. That
saturation records the same separator degree already measured by the
origin-degree computation. It does not produce a degree lower bound of
shape `N / α^d` with `α < 2`.

Symmetric cubics `e_1+e_2+e_3` have origin degree `3` at `N = 12` and at
`N = 15`, matching `floor(N/4)` on the range checked. That is a
constant-factor statement at fixed degree `3`. It does not change the
exponential base of the degree-`d` induction.

## What this does not show

The ratio `2` is attained, so this descent cannot be assigned a uniform
factor `α < 2`. Some other instances have a strictly smaller ratio: `e_2`
on `N = 9` has origin degree `3` and minimum derivative origin degree `5`.
A different global argument could still beat base `2`. No such argument
was obtained here, and the finite tables are not an asymptotic theorem.

The Wave 24 ceilings remain the verified universal bounds.
