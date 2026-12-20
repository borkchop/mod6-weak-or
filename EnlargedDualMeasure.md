# Dual measures on the enlarged vanishing set

A degree-`K` origin separator of `Z(q)` vanishes on

```
S(q, K) = { a : q(a) = 1 and Z(D_a q) has no unrestricted F_3 separator of degree ≤ 2K+1 }.
```

The enlarged set is `E(q, K) = Z(q) ∪ S(q, K)`. Any `F_3` measure `μ`
supported on `E(q, K)` with `μ(0) ≠ 0` and vanishing moments through
degree `K` therefore excludes every degree-`K` separator of `Z(q)`.

The alternating measure on a disjoint cube inside `E(q, K)` is one
explicit witness. The same exclusion applies to an arbitrary measure on
`E(q, K)`, including a measure whose support is not a cube.

These statements are Lean theorems in
`Mod6WeakOR/EnlargedDualMeasure.lean`.

When `K = o(Z(q))`, a degree-`K` separator of `Z(q)` already exists and
vanishes on `S(q, K)`. An enlarged dual through that same degree `K`
therefore cannot exist. The small-cube gate below records that
obstruction exactly.

## Gate

`experiments/enlarged_dual_measure/run.py` computes unrestricted origin
degrees by exact `F_3` elimination. Fully symmetric families reuse one
unrestricted derivative degree per weight; the degree itself is never
taken from a symmetry-restricted separator space.

On every completed row:

* the interpolator separator vanished on every point of `S`;
* the rank jump `rank(deg ≤ K on Z ∪ S) - rank(deg ≤ K on Z)` was `0`;
* the origin evaluation vector stayed outside the span of
  `(Z(q) \ {0}) ∪ S` at degree `K`;
* a dual through degree `K` on `Z ∪ S` was unsatisfiable whenever `S`
  was nonempty and no disjoint `(K+1)`-cube was present;
* a dual through degree `K-1` existed, was rechecked by the independent
  moment verifier, and three tampered witnesses were rejected.

### Symmetric families

| family | N | K | \|S\| | rank jump | 0 in span of Z\{0} ∪ S | largest cube in Z ∪ S | dual at K |
|---|---:|---:|---:|---:|---:|---:|---|
| e1+e2+e3 | 12 | 3 | 0 | 0 | no | 3 / need 4 | S empty |
| e1+e2+e3 | 13 | 3 | 0 | 0 | no | 3 / need 4 | S empty |
| e1+e2+e3 | 14 | 3 | 378 | 0 | no | 3 / need 4 | unsat |
| e1+e2+e3 | 15 | 3 | 560 | 0 | no | 3 / need 4 | unsat |
| e1+e2+e3 | 16 | 4 | 1120 | 0 | no | 4 / need 5 | unsat |
| BBR mod 4 | 14 | 3 | 378 | 0 | no | 3 / need 4 | unsat |
| BBR mod 4 | 16 | 4 | 1120 | 0 | no | 4 / need 5 | unsat |
| BBR mod 8 | 12 | 1 | 870 | 0 | no | 1 / need 2 | unsat |
| BBR mod 8 | 16 | 2 | 0 | 0 | no | 2 / need 3 | S empty |

At these arities BBR mod 4 coincides with `e1+e2+e3`. Hard weights for
`e1+e2+e3` first appear at `N = 14`, matching the earlier vanishing-set
gate. Adjoining `S` does not raise the disjoint-cube dimension and does
not put the origin into the degree-`K` span.

### Trace and random samples

`Tr(x^3)` is the quadratic Gold function. `Tr(x^7)` is the cubic trace
sample. Both, and two random cubics and two random quartics at each
`N = 8..12`, had empty `S` at `K = o(Z(q))`. The same empty-`S` result
holds for `Tr(x^3)` and `Tr(x^7)` at `N = 13, 14, 15`.

The `N = 16` trace rank/span/dual computation was stopped on request.
Random cubics and quartics at `N = 13..16` were not completed.

## Replay

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Mod6WeakOR/Axioms.lean
python3 -B experiments/enlarged_dual_measure/verify.py
python3 -B experiments/enlarged_dual_measure/run.py --nmin 8 --nmax 12 --random-samples 2 --workers 4
python3 -B experiments/enlarged_dual_measure/run.py --nmin 13 --nmax 16 --random-samples 0 --workers 4 --families e123,bbr_mod4,bbr_mod8 --append
```
