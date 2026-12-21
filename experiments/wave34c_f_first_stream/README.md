# Wave 34C: structured F-first streaming F_2 elimination

This note records the structured F-first siege of the standing finite
ceilings `d = 3, N = 27` and `d = 4, N = 36`. No new search is started by
the replay script.

## Verdict

**No capture.** No structured non-symmetric `F` survived full elimination
at `d = 3, N = 28`. The `d = 4, N = 37` catalogue was not reached before
the wall-clock stop. The standing records remain `d = 3 → N = 27` and
`d = 4 → N = 36`.

The search produced dual certificates, not a joint `(q, F)` lower-bound
theorem. Pure cyclic cubics are killed by the classical 4-cube dual of
size `15`. Cyclic quadratic-plus-cubic forms produced larger odd duals of
size `87` to `119`. Those certificates kill the listed polynomials. They
do not quantify over every degree-3 ternary `F`.

## Algorithm

For a fixed `F ∈ F_3[x_1..x_N]` of degree `≤ d` with `F(0) = 0`, every
nonzero Boolean zero of `F` contributes the equation `q(x) = 1` over
`F_2`. The `q`-variables are the monomials of degree `1..d`:

| `d` | `N` | `q`-variables |
|---:|---:|---:|
| 3 | 28 | 3682 |
| 4 | 37 | 74518 |

The engine never stores the full equation matrix. It streams zeros into
an incremental `F_2` basis (`uint64_t[58]` at `d = 3, N = 28`) and
early-aborts on `0 = 1`. A surviving consistent system is back-substituted
and checked on the whole cube.

Symmetric profiles were used only as controls:

* `F = 2 e_2 + e_3` at `N = 27` is consistent and recovers the known pair
  with `q = e_1 + e_2 + e_3`.
* The same `F` at `N = 28` is inconsistent. The extracted dual has size
  `1941`.

## Completed structured coverage at `d = 3, N = 28`

The interrupted catalogue finished 20 non-symmetric families. Every one
aborted with `0 = 1`.

| family | dual size `|S|` | note |
|---|---:|---|
| cyclic cubic offsets `(1,2)`, `(1,3)`, `(1,4)`, `(1,5)`, `(1,7)`, `(2,5)`, `(2,7)`, `(3,7)`, `(3,8)`, `(4,9)` | 15 | 4-cube `{0,1}^4 \ {0}` |
| cyclic quadratic step plus cubic | 87..119 | larger odd duals |

The remaining catalogue entries (Paley, twisted blocks, bilinear tensors,
dihedral, affine `F_3` tiles, Dickson-like windows, norm-trace blocks,
projective incidence, skewed quadratic-plus-cubic) were not finished
after the stop order. `d = 4` at `N = 36` and `N = 37` was not run.

## Dual-certificate anatomy

A dual is an odd set `S ⊆ Z(F) \ {0}` on which every degree-`≤ d`
monomial has even parity.

The size-15 certificates are the nonzero points of a coordinate 4-cube.
On a 4-cube every monomial of degree at most 3 meets an even number of
cube points, and 15 is odd. A homogeneous cyclic cubic vanishes on every
weight-1 and weight-2 point, so the cube lies in `Z(F)`. This is the
already-known `(d+1)`-cube obstruction, not a new joint lower bound.

The quadratic-plus-cubic cyclic duals are larger and are not coordinate
cubes. Their sizes stay far below the number of zeros of `F` (about
`9 · 10^7`). No universal size or shape emerged that would force every
structured `F` to carry the same dual.

## Replay

```
bash experiments/wave34c_f_first_stream/run_all.sh
```

The standalone verifier does not link the search engine. It rebuilds
`F` and `q` from the stored coefficients, checks every dual by the three
defining conditions, checks the `N = 27` capture on all `2^27` inputs,
and rejects a tamper of every certificate.

## Not claimed

No pair at `d = 3, N ≥ 28` or `d = 4, N ≥ 37`. No proof that
`N_max(3) = 27` or `N_max(4) = 36`. No asymptotic break of
`Ω(log N)` or `O(√N)`. No Lean module.
