# Wave 43F: coupled dual certificates at small `(d, N)`

This directory records an exact census of ternary partner degree and
pointed `F_3` dual measures for unrestricted binary polynomials. The
exponential base of the Tardos–Barrington lower bound is not reduced.

Replay the independent checker:

```
bash experiments/wave43f_coupled_dual/run_all.sh
```

The checker prints

```
VERIFIED
MUSE_3_GATES_OK
BASE_CRUSHED no
TAMPER_REJECTED
```

Rebuild the census with

```
g++ -O3 -std=c++17 -o /tmp/wave43f_solver experiments/wave43f_coupled_dual/solver.cpp
/tmp/wave43f_solver --outdir experiments/wave43f_coupled_dual/artifacts
```

## Quantities

For a binary polynomial `q` with `q(0) = 0`:

* `origin` is the least degree of a multilinear `F_3` polynomial equal to
  `1` at the origin and `0` on `Z(q) \ {0}`.
* `d3` is the recorded degree of an explicit partner `F` with `F(0) = 0`
  and `F(x) != 0` on `Z(q) \ {0}`. The column `exact = 1` means this
  degree meets the proved lower bound `ceil(origin / 2)`. Otherwise the
  recorded value is an upper bound, and `d3_lo = ceil(origin / 2)`.
* A dual through degree `K` is a measure `mu` on `Z(q)` with `mu(0) != 0`
  whose moments vanish on every monomial of degree at most `K`.

The solver covers `d = 2` at `N = 11, 12` and `d = 3` at `N = 12..16`.
Families are the symmetric sum `e_1+...+e_d`, the single elementary
function `e_d`, Gold traces, Kasami traces, Maiorana–McFarland bent
quadratics, three random seeds, and the parity function.

## Census summary

The minimum recorded partner degree on these sizes is `3` for both
`d = 2` and `d = 3`. It is attained by the symmetric sum, which still
admits a degree-`d` partner. Linear parity also keeps a small partner
degree: `3` at `N = 11..13`, `4` at `N = 14, 15`, and `5` at `N = 16`.

Random, Gold, Kasami, and bent instances have larger origin degree.
On this range the random cubic origin degree is `6, 6, 7, 7, 8` at
`N = 12..16`. That growth is linear in `N` on the sampled range. It is
not a uniform proof that every degree-`d` polynomial needs partner
degree larger than `d` once `N` exceeds `C * alpha^d` with `alpha < 2`.

## Dual geometry

After a short sparsification pass, many degree-`2` duals have support
`8` and `F_2`-rank `3`. Bent duals at `N = 11, 12` and the Gold dual at
`N = 12` have weight census `{0:1, 1:3, 2:3, 3:1}`, the weight pattern of
a coordinate `3`-cube. The Gold cubic dual at `N = 12` has support `16`
and rank `4`, the size of a `4`-cube.

Those supports match the elementary obstruction that a zero set
containing a linear flat of dimension `K+1` carries a dual through
degree `K`. The same obstruction is already limited by the dimension of
zero flats of a degree-`d` polynomial, and it does not change the
exponential base.

Random cubic duals are less rigid. At `N = 12` the recorded supports are
`70`, `20`, and `70`, with ranks `9`, `5`, and `9`. No single closed-form
measure was found that remains a dual for every degree-`d` zero set.

## Muse gates

* Linear gate: the repository bound `N <= 6d+1` for linear `q` remains
  in force. The checker revalidates the degree-`1` pair at `N = 5`.
  Any candidate ceiling below `6d+1` is rejected by this gate. The
  census itself shows linear partner degree staying far below the
  origin degree of a random cubic of the same arity.
* BBR gate: the checker revalidates the degree-`2` two-block pair at
  `N = 10` and the degree-`3` symmetric pair at `N = 27`. Both sizes
  sit on the `Theta(d^2)` scale of the Barrington–Beigel–Rudich
  construction.
* Random gate: the stored random tables have `q(0) = 0` and algebraic
  degree at most `d`, and each stored partner is nonzero on the
  corresponding zero set.

## What is not claimed

No inequality `N <= C * alpha^d` with `alpha < 2` is proved. No
asymptotic improvement of `d = Omega(log N)` is proved. Several recorded
`d3` values are upper bounds only: the local search did not certify
that every lower degree fails. The dual files are explicit witnesses
for the listed instances, not a uniform family for every `q`.
