# Wave 24F: universal duals and Tardos–Barrington ceilings

This wave quantifies the translation/design bound over **every** binary
polynomial of degree at most `d`, not over a fixed zero set. The bound is
already formalized as `Design.weakOR_bound`. The new Lean module
`Mod6WeakOR/Wave24fTB.lean` records the comparison with the 1998
Tardos–Barrington threshold and the matching universal dual.

Replay:

```
bash experiments/wave24f_tb_dual_induction/run_all.sh
```

Each verifier prints `VERIFIED` and `TAMPER_REJECTED`. The Lean module
builds with `lake build Mod6WeakOR.Wave24fTB`, with no `sorry` and no
`native_decide`.

## Universal ceiling

For every weak-OR pair of degree `d`,

```
N ≤ d · (2^{d+1} + 1).
```

This is `Wave24f.weakOR_design_ceiling`. The separator is `1 - F²` of
degree at most `2d`, and `Design.separator_bound` gives
`N ≤ 2^d · (2d) + d`.

The exact Tardos–Barrington threshold, restricting the ternary factor
first, is

```
T(d) = (d+1) + 2 ∑_{i=1}^d (d+1-i) binom(d+1, i) = (d+1)(2^{d+1} - 1).
```

A degree-`d` representation is impossible for every `N ≥ T(d)`, so
`N_max(d) ≤ T(d) - 1`. The identity is `Wave24f.tbThreshold_eq_paper`.

| `d` | design ceiling | TB `N_max` | design beats TB |
|---:|---:|---:|---|
| 1 | 5 | 5 | equal |
| 2 | 18 | 20 | yes |
| 3 | 51 | 59 | yes |
| 4 | 132 | 154 | yes |
| 5 | 325 | 377 | yes |

`Wave24f.weakOR_lt_tbThreshold` is the Lean statement that every
degree-`d` pair with `d ≥ 2` satisfies `N < T(d)`.

The same ceiling remains `2^{Θ(d)}`. It improves the finite comparison
with Tardos–Barrington and the leading term from `4d 2^d` to `2d 2^d`,
and it does **not** give `d = ω(log N)`.

## Universal dual

`Wave24f.universal_dual`: if `N > d · (2^{d+1} + 1)`, then **every**
binary `q` of degree at most `d` has a ternary design on `Z(q)` through
degree `2d`. The weights are normalized at the origin and annihilate
every monomial of degree at most `2d`. This is the dual form of the
column obstruction `delta_not_mem`, and it holds for every degree-`d`
`F_2` polynomial.

A mixed-characteristic product identity also holds pointwise: if
`Z(q) ∩ Z(F) = {0}`, then `(1 - λ(q))(1 - F²)` is the origin indicator
on the Boolean cube, where `λ` is the `{0,1}`-lift. The `{0,1}`-lift of a
degree-`d` binary polynomial need not have small `F_3`-degree, so that
identity does not by itself improve the design ceiling.

## Stronger quadratic ceiling

If the binary factor has degree at most 2, `quadratic_origin` gives
separator degree at least `N/3`. With partner degree `d` one has
`N/3 ≤ 2d`. For `d = 2` this is `N ≤ 14`. The Lean theorem is
`Wave24f.quadratic_partner_ceiling`. The non-symmetric Lean witness at
`N = 10` shows that the older symmetric ceiling `8` is not the general
`d = 2` maximum.

## Finite records checked here

Symmetric exhaustive search, independently replayed:

| `d` | symmetric maximum `N` | first failure |
|---:|---:|---:|
| 2 | 8 | 9 |
| 3 | 27 | 28 |
| 4 | 36 | 37 |

The degree-3 pair `q = e_1+e_2+e_3`, `F = e_2 + 2 e_3` works at `N = 27`
and fails at weight 28. The degree-4 pair `q = e_1+e_2+e_3+e_4`,
`F = e_2+e_3+e_4` works at `N = 36` and fails at weight 37.

The two-block degree-2 witness at `N = 10` is rechecked on all `2^{10}`
inputs. Blocks of size 6 fail, because weight 6 is even and `6² ≡ 0 (mod 3)`.

## What remains open

The design induction still doubles the ternary degree at each drop of
binary degree, so the universal ceiling is exponential in `d`. A
sub-exponential ceiling, or a proof that `N_max(3) = 27` or
`N_max(4) = 36`, is not established here. Sampled cubics on at most 12
bits have origin degree well above the design floor, while
`e_1+e_2+e_3` meets the block constant `N ≤ 4K+3`; that constant is not
proved for every cubic.
