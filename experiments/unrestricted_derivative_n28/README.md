# Unrestricted derivative origin degrees of `e1+e2+e3`

Convention: `q(x) = 0` iff `|x| ≡ 0 (mod 4)`, and

```
D_a q(x) = q(x+a) + q(x) + q(a).
```

The unrestricted origin degree `o(Z(D_a q))` is the least degree of an `F_3`
polynomial that is `1` at the origin and `0` at every other zero of `D_a q`.
It is **not** the `S_A × S_B`-invariant degree. The invariant figure is only
an upper bound, because `3` divides `|S_A × S_B|` and averaging is unavailable
over `F_3`.

The hard-shift set at `N = 28` is

```
S = { a : q(a) = 1 and o_unrestricted(Z(D_a q)) ≥ 14 }.
```

## Decision

**`S` is nonempty.** The weight-`2` shift `a = e_0 + e_1` satisfies `q(a) = 1`
and `o(Z(D_a q)) = 14`.

The exact active-shift reduction needs `o(Z(D_a q)) > 2K+1`. At `N = 28` the
origin degree of `e1+e2+e3` is `7`, so a degree-`7` separator is forced to
vanish only when the unrestricted derivative degree is at least `16`. The
weight-`≡ 2 (mod 4)` class has unrestricted degree `14`, which meets the
stated threshold `14` and stays two below `16`. The [subsequent exact
gate](../exact_derivatives/README.md) reaches `16` at weights 7, 11, 17, 21.

Lower bound: fourteen disjoint coordinate pairs span a zero cube of dimension
`14` inside `Z(D_a q)`. This is Lean:

- `e1e2e3_weightTwo_deriv_separator_degree_ge_fourteen`
- `e1e2e3_weightTwo_deriv_originDegree_ge_fourteen`
- `e1e2e3_unrestricted_hardShift_nonempty_N28`

Upper bound: the product of even-cube origin separators on `A = supp(a)` and
`B = [28] \ A` has degree `1 + 13 = 14` and was checked on all `67108864`
even-even zeros.

The same even-even law gives exact unrestricted degree `N/2` for every
weight `≡ 2 (mod 4)` at even `N`. At `N = 28` those seven weights all have
unrestricted degree `14`, so they all lie in `S`.

## Dual certificate

The `14`-cube of pair vectors carries alternating weights `(-1)^{|T|}`.

- support `16384`
- origin weight `1`
- all `114159428` monomials of degree `≤ 13` have moment `0`
- tampered witness rejected

Independent checkers: `cube_dual.c` (full moment array) and `verify_dual.py`
(closed-form free-pair argument).

## Exact unrestricted degrees, positive weights

`N ≤ 18` values are full unrestricted `F_3` interpolation. They are not
invariant degrees.

| N | 1 | 2 | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 | 17 | 18 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 |  |  |  |  |  |
| 14 | 6 | 7 | 8 | 7 | 7 | 7 | 7 | 7 | 6 | 8 | 7 |  |  |  |
| 16 | 7 | 8 | 10 | 8 | 8 | 8 | 8 | 8 | 8 | 10 | 8 | 7 |  |  |
| 18 | 7 | 9 | 11 | 8 | 9 | 10 | 9 | 9 | 8 | 11 | 9 | 7 | 11 | 9 |

At `N = 12` every positive weight has unrestricted degree `6`, while the
invariant degree of weight `9` is `12`.

For even `N` and `|a| ≡ 2 (mod 4)`,

```
o_unrestricted(Z(D_a q)) = |a|/2 + (N-|a|)/2 = N/2.
```

This is exact at `N = 12,14,16,18,20,24,28`.

For the remaining positive weights at `N = 20,24,28`, the follow-up
[degree table](../exact_derivatives/degrees.tsv) gives matching primal
and dual certificates. The original recording script below retains the
historical bounds of this experiment.

At `N = 14` the hard threshold for `K = 3` is `8`. The unrestricted table
recovers the hard weights `{3,13}` already recorded by the enlarged-vanishing
gate.

## Replay

```sh
cd experiments/unrestricted_derivative_n28
gcc -O3 -std=c11 -o cube_dual cube_dual.c
gcc -O3 -std=c11 -o even_product_sep even_product_sep.c
./cube_dual --write artifacts/weight2_n28.dual
./cube_dual --tamper
python3 -B verify_dual.py artifacts/weight2_n28.dual
./even_product_sep 28 2
./even_product_sep 28 6
./even_product_sep 28 14
python3 -B record_tables.py
```

Lean:

```sh
lake build Mod6WeakOR.UnrestrictedDerivativeN28
lake env lean Mod6WeakOR/Axioms.lean
```
