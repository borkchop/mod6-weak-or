# Strike 7: `{0,1}`-separator and square-form gap

**Verdict: PARTIAL SCALING.** On `e1+e2+e3` at `N = 14` the linear origin
degree is `o = 3`, while every origin separator of degree at most `4` takes
the value `2` somewhere off `Z(q)`. That exhaustive fact forces
`d_3^{01} >= 5` and `d_3^sq = 3 > ceil(o/2) = 2`. It is a finite certified
gap on the linear floor. It is not an asymptotic lower bound, and the exact
value of `d_3^{01}` at `N = 14` is only known to lie in `{5,6}`.

No Lean file was added. No pull request.

## Definitions

All degrees are unrestricted `F_3` degrees on `{0,1}^N`.

* `o(Z(q))`: least degree of `P` with `P(0) = 1` and `P = 0` on `Z(q)\{0}`.
* `d_3^{01}(q)`: same interpolation, plus `P(x) in {0,1}` at every point of
  the cube.
* `d_3^sq(q)`: least degree of `b` with `b(0) = 0` and `b(x) in {1,2}` on
  `Z(q)\{0}`.

If `deg b <= D`, then `P = 1 - b^2` is a `{0,1}`-valued separator of degree
at most `2D`. So `d_3^{01} >= 5` rules out every degree-`2` partner.

On `Z(q)` a separator is already `{0,1}`-valued: `P(0) = 1` and `P = 0` on
`Z(q)\{0}`. The `{0,1}` constraint can only fail on the complement
`{0,1}^N \ Z(q)`. A dual supported only on `Z(q) ∪ {0}` therefore cannot
separate `d_3^{01}` from `o`. That quadratic-moment route is vacuous, and
it was not used.

## The `N = 14` certificate

`q = e1+e2+e3` vanishes iff `|x| ≡ 0 (mod 4)`. `|Z| = 4096`.

| quantity | value | certificate |
|---|---:|---|
| `o` | 3 | degree-3 separator `e123_n14.sep3`, dual of degree 2 with support 65 |
| degree-3 separator space | unique | affine dimension `0` |
| that unique separator | takes value `2` on 6890 complement points | so `d_3^{01} >= 4` |
| degree-4 separator space | dimension `14` | `e123_n14_D4.affine` |
| `{0,1}` points in that space | none | exhaustive check of all `3^14 = 4,782,969` candidates |
| `d_3^{01}` | `5..6` | lower bound above; upper bound `6` from `1 - b^2` |
| `d_3^sq` | 3 | degree `<= 2` is impossible; `b = C(|x|, 3) mod 3` works |

The degree-4 affine basis is one particular separator together with 14
kernel vectors. Each kernel vector vanishes on `Z(q)` and has degree at
most `4`. The verifier rebuilds `q`, checks that basis, recomputes the
affine space from scratch, and re-enumerates both bases. Both runs report
`UNSAT checked=4782969`.

Tamper tests, all rejected:

* the degree-3 separator offered as a `{0,1}` witness;
* one flipped dual weight;
* one flipped coefficient of the saved particular solution;
* the zero partner offered as a square-form witness.

## Replay

```sh
python3 -B experiments/strike7_square_form_mechanism/verify.py
```

The verifier compiles `affine_sep.c`, `enum_01.c`, and `deg2_dfs.c`, then
finishes in well under 180 seconds. Expected tail:

```
VERIFIED 17/17
N14_D4_UNSAT checked=4782969
TAMPER_REJECTED
BBR_SANITY_OK
```

## Settled table

`o` for `e1+e2+e3` is the already certified origin degree. Square-form
lower bounds at `N = 8` are the independent DFS in `deg2_dfs.c`. `{0,1}`
degrees that are exact have a checked witness and, where the lower bound
is not `o` itself, an UNSAT check one degree below.

| family | N | `o` | `d_3^sq` | `d_3^{01}` | status |
|---|---:|---:|---:|---|---|
| `e1+e2+e3` | 8 | 2 | 1 | 2 | exact |
| `e1+e2+e3` | 10 | 2 | 1 | 2 | exact |
| `e1+e2+e3` | 12 | 3 | UNKNOWN | 3 | degree-2 square search timed out |
| `e1+e2+e3` | 14 | 3 | 3 | `5..6` | `d_3^{01} >= 5` exhaustive |
| `e1+e2+e3` | 16 | 4 | UNKNOWN | UNKNOWN | not run |
| `e1+e2` | 8 | 4 | 3 | 5 | exact |
| `Tr(x^7)` | 8 | 4 | 3 | `4..5` | degree-4 `{0,1}` search timed out |
| hyperbolic Dickson `r = 4` | 8 | 4 | 3 | 5 | exact |
| hyperbolic Dickson `r = 4`, plus `x_0` | 8 | 4 | 3 | 5 | exact |
| elliptic Dickson `r = 4` | 8 | 4 | 3 | 4 | exact |

The elliptic row separates the two gaps: `d_3^{01} = o = 4`, while
`d_3^sq = 3 > ceil(o/2)`. A square-form gap does not require a `{0,1}` gap
of the same size.

## BBR sanity gate

The same square-form step accepts the Barrington–Beigel–Rudich calibration
`e1+e2+e3` at `N = 8`: `b(x) = |x| mod 3` has degree `1`, and
`P = 1 - b^2` is a `{0,1}` separator of degree `2 = 2d`. The degree-2 DFS
returns SAT on that instance. The `N = 14` obstruction does not fire there,
because a degree-2 `{0,1}` separator exists.

## What this does not prove

* No complement-supported dual, flattening rank, or Nullstellensatz
  identity was extracted that scales past this finite table.
* `d_3^{01}(e1+e2+e3)` at `N = 14` was not decided between `5` and `6`.
* `d_3^sq(e1+e2+e3)` at `N = 12` and every `N = 16` entry stay UNKNOWN.
* `Tr(x^7)` at `N = 8` has `d_3^sq = 3` and `d_3^{01} <= 5`; whether the
  `{0,1}` degree is `4` or `5` is UNKNOWN.

The strongest proved statement is the finite implication above: at
`N = 14`, the `{0,1}` constraint on the complement raises the separator
degree of `e1+e2+e3` from `3` to at least `5`, and therefore raises the
square-form partner degree from the linear prediction `2` to exactly `3`.
