# Wave 43E: coupled Hasse interpolation on unions of small flats

This wave tests whether unions of intersecting `F_2`-flats of dimension at
most `2d`, together with `F_3` interpolation, Hasse-derivative rank, and
coupled directional-derivative fibers, prove
`N ≤ C · α^d` with `α < 2`, or `d = ω(log N)`.

Replay:

```
bash experiments/wave43e_coupled_hasse_flats/run_all.sh
```

The independent verifier prints `VERIFIED`, `MUSE_3_GATES_OK`,
`BASE_CRUSHED no`, and `TAMPER_REJECTED`. Each binary is capped at three
minutes.

## Verdict

The attack does not beat base 2. No bound `N ≤ C · α^d` with `α < 2` is
proved, and `d = ω(log N)` is not proved. The unrestricted ceiling on
`main` remains the flat-weight bound with leading term `(4/3) d 2^d`.
No Lean module is added.

## Why the union does not bypass the single-subspace obstruction

Let `Z(q)` be the Boolean zero set of a degree-`d` polynomial over `F_2`
with `q(0) = 0`. Every nonzero zero `x` spans the linear 1-flat
`{0, x} ⊆ Z(q)`. Therefore the union of all linear zero flats of
dimension at most `2d` equals `Z(q)`. Interpolation of
`P = 1 - F²` on that union is interpolation on `Z(q)`, which is the
ordinary origin-degree problem already used by the design and
flat-weight engines.

The same collapse appears for 2-flats on every fixture tested here:
linear `N = 5`, two-block `N = 10`, symmetric cubic `N = 8` and `N = 12`,
and random cubics at `N = 8, 10, 12`. Every zero lies on some linear
zero 2-flat, so the union again equals `Z(q)`.

If `U ⊆ Z(q)`, then `o_{F_3}(U) ≤ o_{F_3}(Z(q))`. A union smaller than
`Z(q)` can only make the origin-degree lower bound weaker. Coupled
along-flat Hasse data of `P` on a union `U ⊆ Z(q)` are the restrictions
of one ambient polynomial that vanishes on `U \ {0}` and equals `1` at
the origin. That is again the origin-degree condition on `U`.

Wave 33A supplies degree-`d` polynomials with `N ≤ 2^d` and no single
`(2d+1)`-dimensional zero subspace. Replacing that subspace by the union
of smaller zero flats reconstructs `Z(q)` and does not produce a new
dimension parameter.

## Drop-degree flats

A flat on which `deg(q)` drops, but `q` does not vanish identically, need
not lie in `Z(q)`. On the two-block witness at `N = 10`, the union of
2-flats whose restriction has degree `< 2` is the full 10-cube. The
origin degree of that cube is `10`, which exceeds `2d = 4`. The pair
still exists, with `deg(P) = 4`. Treating drop-degree flats as vanishing
sets is therefore unsound: `P` is forced to vanish only on `Z(q)`.

## Directional-derivative fibers

If `D_v q = 0` on a set `W`, then `q` is constant on the fibers
`{x, x xor v}` inside `W`. On the two-block witness there is a direction
with `W` equal to the full cube, so zeros come in pairs. On each nonzero
zero fiber the known partner satisfies `P(x) = P(x xor v) = 0`. The
separator still has degree `4 = 2d`. The coupled values do not remove
the degree doubling in the product `P(x) P(x xor v)`.

## Computational table

Origin degree is the least `F_3` degree of a polynomial equal to `1` at
the origin and `0` on the rest of the indicated set.

| instance | `d` | `N` | `o(Z(q))` | 2-flat union | `o(U)` | forces `deg F > d` |
|---|---:|---:|---:|---|---:|---|
| linear parity | 1 | 5 | 2 | equals `Z` | 2 | no |
| two-block | 2 | 10 | 4 | equals `Z` | 4 | no |
| `e_1+e_2+e_3` | 3 | 8 | 2 | equals `Z` | 2 | no |
| `e_1+e_2+e_3` | 3 | 12 | 3 | equals `Z` | 3 | no |
| random cubic, seed 1 | 3 | 8 | 4 | equals `Z` | 4 | no |
| random cubic, seed 2 | 3 | 10 | 5 | equals `Z` | 5 | no |
| random cubic, seed 4 | 3 | 12 | 6 | equals `Z` | 6 | no |
| random quartic, seed 3 | 4 | 10 | 5 | — | — | no |

The random cubic at `N = 12` has origin degree `6 = 2d`, so a degree-`6`
separator of `Z(q)` still exists. A uniform claim that every cubic at
this length forces `deg F > 3` would be false.

The symmetric cubic keeps origin degree `3` at `N = 12` and `N = 13`,
and the recorded pair works at `N = 27`. Any sound lower-bound method
must leave that witness standing.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A. Degree 1 | Linear pair at `N = 5 ≤ 6·1+1`, origin degree `2`; even-weight origin degree at `N = 7` is `3` | pass |
| B. BBR / recorded witnesses | Pairs at `N = 10, 27, 36, 66`; 2-flat interpolation on the `N = 10` witness has origin degree `4 = 2d` | pass |
| C. Random `q` | Random cubics at `N = 8, 10, 12` have origin degree at most `6`; the `N = 12` sample has origin degree `6` | pass |

## Analytic obstruction to `α < 2`

A proof of `deg_3(F) > d` from this attack would need, for every
degree-`d` binary `q`, a union `U ⊆ Z(q)` of flats of dimension at most
`2d` with `o_{F_3}(U) > 2d`, once `N > C · α^d`.

Three facts block that conclusion.

1. The union of all admissible zero flats contains every 1-flat in
   `Z(q)`, hence equals `Z(q)`. The interpolation lower bound is then
   exactly `o_{F_3}(Z(q)) > 2d`.
2. The design and flat-weight engines already convert
   `o_{F_3}(Z(q)) ≤ 2d` into a ceiling `Θ(d · 2^d)`. No new estimate
   of `o_{F_3}(Z(q))` is obtained from the flat decomposition.
3. The recorded pairs at `N = 27` (`d = 3`), `N = 36` (`d = 4`) and
   `N = 66` (`d = 6`) satisfy `o_{F_3}(Z(q)) ≤ 2d`. On those instances
   every union inside `Z(q)` has origin degree at most `2d`.

The single-zero-subspace obstruction of Waves 33A and 38F is therefore
not bypassed. The exponential base remains `2`.

## Not claimed

No bound `N ≤ C · α^d` with `α < 2`. No bound `2^{o(d)}`. No proof that
`d = ω(log N)`. No new `N_max` record.
