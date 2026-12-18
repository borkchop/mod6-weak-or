# Shift polarization and flat hitting

Re-derived from the quadratic sketch. `lake build` of `Mod6WeakOR.ShiftPolarization`, `Mod6WeakOR.FlatHitting`, `Mod6WeakOR.OriginSeparator`, and `Mod6WeakOR.Axioms` succeeds. Every new theorem prints axioms `[propext, Classical.choice, Quot.sound]`. No `sorry` and no `native_decide`.

## What is proved

A nonzero `F₃`-polynomial of degree `≤ d` on `M` bits has at least `2^{M-d}` nonzeros (`bp_nonzero_card`). Translation by an `F₂` vector preserves that degree. The product of the `2^r` translates therefore has degree `≤ 2^r d`. If it is nonzero on an `r`-dimensional subspace and `M ≥ 2^r d + r + 1`, some further point makes the polynomial nonzero on an `(r+1)`-dimensional subspace.

An `F₂`-polynomial of degree `< k` sums to `0` on every `k`-dimensional subspace (`subspace_sum_low_degree`). The number of nonzero points is odd, so the zero set meets every `k`-flat away from the origin. An origin separator cannot be nonzero on a whole `k`-flat.

For `deg q ≤ a` the two facts meet at `k = a+1`. There is no origin separator of degree `d` once

`2^a d + a + 1 ≤ M`

(`no_origin_separator`). A weak-OR pair produces such a separator of degree `≤ 2 · deg F` via `1 - F²`. Hence, on a ground set of size `M`, with `deg q ≤ a` and `deg F ≤ b`,

`M ≤ 2^{a+1} b + a`

(`weakOR_ground_le`).

| `deg q` | separator obstruction | origin-separator degree | weak-OR ground set |
| --- | --- | --- | --- |
| `≤ 2` | `M ≥ 4d + 3` | `(M-3)/4 + 1 ≤ d` for `M ≥ 3` | `M ≤ 8b + 2` |
| `≤ 3` | `M ≥ 8d + 4` | `(M-4)/8 + 1 ≤ d` for `M ≥ 4` | `M ≤ 16b + 3` |

The quadratic row is `floor((M-3)/4)+1`, not `floor(M/3)`. It matches `floor(M/3)` at `M = 3, 4, 7, 8` and is short by one at `M = 6` (`1` against `2`). The cubic row is `floor((M-4)/8)+1`, not `floor(M/4)`. Both are sharp at separator degree `0`: a quadratic OR exists only for `M ≤ 2`, and the OR function is cubic exactly through `M = 3`.

For degree `≤ 2` this replaces the previous ground-set bound `M ≤ 20b + 9` by `M ≤ 8b + 2`. For degree `≤ 3` it replaces the Cohen–Tal shape `√(2M) - 2 ≤ 2b (log₂ M + 2)` by the linear bound `M ≤ 16b + 3`.

## Polarization, and why it does not give `floor(M/3)`

For quadratic `g`, `g(x+a) + g(x) = g(a) + B(x,a)`. The coefficient vector `c(a)_i = B(e_i, a)` is linear in `a`, so `c(a+b) = c(a) + c(b)`. Each coordinate contributes `0` or `2` to the sum of Hamming weights, and

`wt(c(a)) + wt(c(b)) + wt(c(a+b)) ≤ 2M`

(`hamWt_additive_triple`). Therefore the three supports cannot all exceed `2M/3` (`quadratic_derivative_supports_not_all_heavy`). That obstruction is proved. The forcing half of the sketch — an origin separator of degree `< M/3` produces three active shifts whose supports all exceed `2M/3` — is not. The counting half alone does not imply `o_{F₃}(Z(g)) ≥ floor(M/3)`.

## The cubic shift count does not close

For a cubic, `D_a g` is quadratic and `D_a D_b g` is affine. Applying the quadratic theorem to each `D_a g` lower-bounds `o(Z(D_a g))`, which need not be a function of `o(Z(g))`. Second-derivative supports are not uniformly larger than `2M/3`.

Exact witness, recomputed by Gaussian elimination over `F₃`. Let `g = e₁ + e₂ + e₃` on `M` bits. Its zero set is the vectors of weight divisible by `4`, and `o_{F₃}(Z(g)) = floor(M/4)` for every `M` from `4` through `16`:

| `M` | `4–7` | `8–11` | `12–15` | `16` |
| --- | --- | --- | --- | --- |
| `|Z|` | `2, 6, 16, 36` | `72, 136, 256, 496` | `992, 2016, 4096, 8256` | `16512` |
| `o` | `1` | `2` | `3` | `4` |

Degree `floor(M/4) - 1` is unsatisfiable and degree `floor(M/4)` is satisfiable in each case. So `floor(M/4)` still holds for this cubic, and it is tight.

At `M = 8` and `a = e₀`, `o(g) = 2` while the normalized derivative `h(x) = g(x+a) + g(x) + g(a)` has `|Z(h)| = 144` and `o(h) = 5`. Over the `64770` ordered pairs of distinct nonzero shifts, the linear support of `D_u D_v g` has minimum `0` (`8322` pairs) and maximum `8`. Since `2·8/3 ≈ 5.333`, supports are not all `> 2M/3`.

The missing ingredient is a transfer from the separator degree of `D_a g` back to `o(g)` that is strictly weaker than the identity. In the argument that does prove a bound, the same gap appears as the degree of a product of translates: `deg ∏_{v ∈ V} P(·+v) ≤ |V| · deg P`, and equality is forced when the translates use disjoint variables. Beating `Ω(log N)` needs that degree cost to be polynomial in the flat dimension.

## What `N` versus `d` follows

Write `N` for the ground-set size, `a = deg q`, and `b = deg F`. The proved bound is

`N ≤ 2^{a+1} b + a`.

In the symmetric regime `a = b = d` this is `N ≤ d · 2^{d+1} + d`, so `d ≥ log₂ N - O(log d)`. It does not break the `Ω(log N)` gap. A bound `o_{F₃}(Z(g)) ≥ M / poly(deg g)` would: the weak-OR separator has degree `≤ 2b`, and with `a = b = d` one would get `d · poly(d) ≥ N`.
