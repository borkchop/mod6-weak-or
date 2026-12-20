# Strike 8 — non-subcube `F₃` duals for `o(Z(q))`

## Verdict: STRUCTURAL LEAD

Elliptic quadratic zero sets carry an explicit two-face dual that beats the
coordinate-cube bound. For every rank `r = 2..6` the constructed measure
certifies `o(Z(q_r)) ≥ r`, while the largest coordinate cube in `Z(q_r)` has
dimension `r-1`. The same origin degree survives `GL(N, F₂)` twists that drop
the cube dimension as low as `1` or `2`. That is genuine non-subcube
zero-forcing.

The lead does not close the mod-6 gap. The certified family is quadratic, the
origin degree is `N/2`, and the linear route needs a growing-degree family at
`N = 2^{ω(d)}`. Duals are supported on subsets of `Z(q)`, including the
derivative slice `S_a = {q = 0, D_a q = 0}` and the two elliptic faces.
`Z(D_a q)` itself leaves `Z(q)`: on `e1+e2+e3` at `N = 8` with `a = e_0`,
`72` of the `144` points of `Z(D_a q)` have `q = 1`. The product
`(1 + (-1)^q) g` is every `Z(q)`-supported measure, so it is recorded only
as a tautology. No tested cubic or quartic at `N = 16, 18, 20` had `o ≤ 3`.

Every dual and separator below passed an independent moment / Möbius checker,
and every tampered copy was rejected (`19/19` extracted witnesses, `5/5`
constructed elliptic duals).

## Exact origin degrees

`o` is the least `F₃` degree of a polynomial equal to `1` at the origin and
`0` on `Z(q) \ {0}`. `cube` is the largest coordinate subcube through `0`
inside `Z(q)`.

| family | N | deg | \|Z\| | o | cube | dual support |
|---|---:|---:|---:|---:|---:|---:|
| elliptic r=3 | 6 | 2 | 28 | 3 | 2 | 12 |
| elliptic r=4 | 8 | 2 | 120 | 4 | 3 | 24 |
| elliptic r=5 | 10 | 2 | 496 | 5 | 4 | 48 |
| Dickson r=4 | 8 | 2 | 136 | 4 | 4 | 16 |
| Dickson r=5 | 10 | 2 | 528 | 5 | 5 | 32 |
| `e1+e2+e3` | 8 | 3 | 72 | 2 | 0 | 10 |
| `e1+e2+e3` | 10 | 3 | 256 | 2 | 0 | 10 |
| `e1+e2+e3` | 12 | 3 | 992 | 3 | 0 | 65 |
| `e1+e2+e3` | 14 | 3 | 4096 | 3 | 0 | 65 |
| `e1+e2+e3+e4` | 10 | 4 | 628 | 4 | 0 | 86 |
| `e1+e2+e3+e4` | 12 | 4 | 3004 | 4 | 0 | 86 |
| `e1+e2+e3+e4` | 14 | 4 | 11456 | 5 | 0 | 623 |
| `e1+e2+e3+e4` | 16 | 4 | 37384 | 5 | 0 | 623 |
| BBR mod 8 | 8 | 7 | 2 | 1 | 0 | 2 |
| BBR mod 8 | 12 | 7 | 496 | 1 | 0 | 2 |
| random cubic seed 20261220 | 8 | 3 | 136 | 4 | 2 | 48 |
| random cubic seed 20261220 | 12 | 3 | 2024 | 6 | 2 | 949 |
| `e1+e2+e3 + x0 x1 x2` | 12 | 3 | 1232 | 3 | 0 | 26 |
| cyclic consecutive cubic | 12 | 3 | 2520 | 8 | 8 | 256 |

Dickson extracted duals are the isotropic coordinate cubes. Cyclic cubic
extracted dual support `256 = 2^8` is likewise a cube. Every other row in
the table has a dual whose support is not a coordinate cube.

`e1+e2+e3` at `N = 8,10` has a 4-dimensional linear zero subspace whose
own origin degree is only `2`. Linear dimension is not an `F₃` origin-degree
bound: the 3-bit XOR lifts to `F₃`-degree `3`. The even-weight hyperplane
at `N = 8` has linear dimension `7`, cube dimension `0`, and `o = 4`.

## The elliptic two-face dual

Write the elliptic form of rank `r` on bits
`(0,1), (2,3), …, (2r-4, 2r-3)` hyperbolic and last pair anisotropic
`x + y + xy`. Freeze the odd bit of every non-switching hyperbolic pair.
Let `F` be the remaining even bits of those pairs.

* Face A: anisotropic pair `00`, switching pair a zero of `xy`, bits in `F`
  free. Weight `(-1)^{|x|}` in `F₃`.
* Face B: switching pair `11`, anisotropic pair nonzero, bits in `F` free.
  Weight `-(-1)^{|x|}` in `F₃`.

Support size is `3 · 2^{r-1}`. The two faces are disjoint, the origin sits
on Face A with mass `1`, and every moment through degree `r-1` vanishes.
Face A alone dies already at degree `2` for `r = 4`. The `+1` over the cube
comes from the glued pair of quadratic slices.

| r | N | o | cube | two-face support | certified cutoff |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 2 | 1 | 6 | 1 |
| 3 | 6 | 3 | 2 | 12 | 2 |
| 4 | 8 | 4 | 3 | 24 | 3 |
| 5 | 10 | 5 | 4 | 48 | 4 |
| 6 | 12 | 6 | 5 | 96 | 5 |

The extracted elliptic duals have the same support sizes. For `r = 4` the
extractor returned exactly these 24 points.

`GL(8, F₂)` twists of elliptic rank `4` kept `o = 4` on all six seeds, while
the coordinate cube fell to `2` on five of them. Dickson rank `4` likewise
kept `o = 4` with cube dimension `1,2,3`. After a change of basis the
coordinate-cube certificate is no longer tight, even on the hyperbolic form.

## Routes A, B, C and the Muse recursion

**Route A.** Affine / linear zero subspaces give a valid dual only after the
`F₃` degree of the restricted coordinates is paid for. On `e1+e2+e3` the
greedy linear zero flat has dimension `4` and origin degree `2`. Uniform
mass on a coordinate hyperplane intersected with `Z(q)` never produced a
degree-1 dual on the tested rows. Chevalley–Warning parity
`|V ∩ Z(q)|` even held on those hyperplanes, and the constant moment still
failed to vanish in `F₃`.

**Route B.** Dropped as a construction. Every measure supported on `Z(q)`
can be written `(1 + (-1)^q) g` after lifting `q` to `F₃`, so the form
gives no bound without an independent degree restriction on `g`. The
certified duals in this directory are explicit supports inside `Z(q)`.

**Route C.** Degree-`≤ 3` separators were excluded for every cubic and
quartic in the scan:

* `e1+e2+e3`: `o = 4` at `N = 16, 18`; at `N = 20`, `o ≥ 5`.
* `e1+e2+e3+e4`: `o = 5` at `N = 16`; `o > 3` at `N = 18, 20`.
* 12 random cubics and 12 random quartics at `N = 16`, 6+6 at `N = 18`,
  3+3 at `N = 20`: all `o > 3`.
* One-monomial flip of `e1+e2+e3` and the cyclic cubic: `o > 3`.
* BBR mod 8 has `o ≤ 2` at these arities, with binary degree `7`.

No degree-`3` or degree-`4` witness with abnormally low origin degree
appeared. The linear route is still open.

**Intersection slices.** The support is
`S_a = {x : q(x) = 0 and D_a q(x) = 0}`. This set always lies in `Z(q)`
and contains the origin. It equals `Z(q) ∩ Z(q(·+a))` precisely when
`q(a) = 0`. When `q(a) = 1` the translate intersection misses the origin,
so the origin dual is built on `S_a` rather than on that intersection.
Face parity of a coordinate is recorded only as a control: an `F₂` parity
constraint is not an `F₃` moment equation.

On the sampled shifts, `o(S_a)` matched `o(Z(q))` for elliptic rank `4`,
Dickson rank `4`, `e1+e2+e3` at `N = 8,10,12,14`, and a random cubic at
`N = 8`. The random cubic at `N = 12` reached slice origin degree `5`
against true origin degree `6`. No slice dual overclaimed the true origin
degree.

## Sanity gates

| instance | o | linear partner `Σ x_i` | `o ≤ 2d` |
|---|---:|---|---|
| `e1+e2+e3` N=8 | 2 | yes | yes (`d=3`) |
| `e1+e2+e3` N=10 | 2 | yes | yes |
| `e1+e2+e3` N=16 | 4 | no | yes |
| BBR mod 8 N=8 | 1 | yes | yes |
| BBR mod 8 N=16 | 2 | yes | yes |
| random cubic N=8 | 4 | no | yes |
| elliptic r=4 | 4 | no | yes (`d=2`) |

The two-face lower bound `o ≥ r` applies to the elliptic quadratic, whose
true origin degree is `r`. It does not claim a large origin degree on the
BBR layers.

BBR calibration `K = 2d` at `N = 2d(d+1)-1`, using the mod-4 member
`e1+e2+e3`:

| d | N | K=2d | separator | slice / cube lower bound |
|---:|---:|---:|---|---:|
| 2 | 11 | 4 | degree `2` separator exists | `2` |
| 3 | 23 | 6 | symmetric separator of degree `5`; no degree-`3` or degree-`4` separator | sampled slices have coordinate-cube bound `0` |

At `N = 14`, `e1+e2+e3` has `o = 3`, and the best sampled slice has origin
degree `3`, so the construction claims `K = 3` and stops there. At `N = 23`
the same family has origin degree `5`, which is at most `K = 6`.

## Replay

Each engine call is capped at 180 seconds.

```sh
g++ -O3 -std=c++17 -fopenmp -o /tmp/strike8_engine \
    experiments/strike8_nonsubcube_linear_dual/engine.cpp
python3 -B experiments/strike8_nonsubcube_linear_dual/run_all.py
python3 -B experiments/strike8_nonsubcube_linear_dual/construct.py
python3 -B experiments/strike8_nonsubcube_linear_dual/intersect.py
python3 -B experiments/strike8_nonsubcube_linear_dual/verify.py
```

`verify.py` rebuilds every moment from the stored support, recomputes each
separator degree by the `F₃` Möbius transform, reconstructs the two-face
duals from the formula, and rejects a tampered weight, a zeroed separator
origin, and an origin-dropped dual.

## Next theorem step

Prove the two-face moment identities for every elliptic rank `r`, including
after an arbitrary `GL` twist, and glue several slices `S_a` with `F₃`
coefficients while keeping the combined support inside `Z(q)`. The
quadratic two-face certificate is the current non-subcube dual.
