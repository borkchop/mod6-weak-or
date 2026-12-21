# Wave 39D: coupled `(q, F)` LP / SDP / SoS duals

This wave asks whether a dual certificate on the **coupled** truth-table
constraints can beat the current universal ceiling, whose leading term is
`(4/3) d 2^d` (base `α = 2`).

The dual is required to see both factors:

- `q` over `F_2`, degree at most `d`;
- `P = 1 - F^2` over `F_3`, degree at most `2d`.

A `q`-alone overlap statistic is recorded only as a dead control.

Replay:

```
bash experiments/wave39d_coupled_dual/run_all.sh
```

Each stage is capped at 180 seconds. The driver also enforces a 15-minute
total cap. The standalone verifier prints

```
VERIFIED
TAMPER_REJECTED
MUSE_3_GATES_OK
BASE_CRUSHED no
```

## Verdict

No bound `N ≤ C α^d` with `α < 2` is obtained, and `d = ω(log N)` is not
proved. The relaxations that stay inside real LP / SDP / Krawtchouk
envelopes remain feasible on the whole scan `d = 1..4`, `N = 6..37`,
including lengths at which no weak-OR pair exists. The exact `F_3` duals
that do fire are classical flat measures. They recover linear-scale
obstructions and do not fire on the live witnesses.

No Lean module is added.

## Relaxations

1. **Exact `F_3` origin duals.** For a zero set `Z(q)`, a degree-`K`
   separator exists if and only if the origin indicator on `Z(q)` lies in
   the span of monomials of degree at most `K`. Failure produces a measure
   `μ` on `Z(q)` with `μ(0) ≠ 0` and vanishing moments through degree `K`.
2. **Real mod-3 separator LP.** Coefficients and carries are lifted to
   reals. Every `F_3` separator remains feasible. The converse fails: the
   LP stayed feasible on parity at `N = 6`, `d = 1`, where the exact
   origin degree is `3 > 2`.
3. **Coupled existence LP.** Lifted ANF coefficients of `q` and `F`, with
   covering `u_x + p_x ≤ 1` off the origin. Real carries make the
   relaxation feasible even at `(N,d) = (6,1)`.
4. **Krawtchouk weight LP.** Layer counts of `Z(q)` and `Z(F)` with the
   sound covering inequality `z_w + p_w ≤ binom(N,w)`. Without a tight
   degree encoding the LP maximises `|Z(q)| = 2^N` for every `N ≤ 37`.
5. **Level-2 SoS.** Boolean moment matrices for the covering pair `(u,p)`
   at `N ≤ 5`. The SDP stayed feasible.
6. **`q`-alone control.** Layer counts with no `P` constraint stay
   feasible through `N = 37`.

## Exact duals

On every recorded degree-1 failure the engine extracts an 8-point dual.
The support is an affine 3-flat through the origin, the values lie in
`{1,2} ⊂ F_3`, `μ(0) = 1`, and every monomial of degree at most `2`
has moment `0`. Padding unused coordinates lifts the same measure to
larger `N`.

That family is the closed form of the tightest duals found here. It
certifies that a zero set containing such a flat has origin degree
greater than `2`. It does **not** apply to every degree-`d` polynomial:
the two-block pair at `N = 10` has origin degree `4 = 2d`, and the
symmetric pairs at `N = 27` and `N = 36` remain live.

Symmetric exhaustive search through `N = 37` gives

| `d` | symmetric maximum `N` |
|---:|---:|
| 1 | 5 |
| 2 | 8 |
| 3 | 27 |
| 4 | 36 |

The unrestricted two-block witness at `N = 10`, `d = 2` sits above the
symmetric maximum `8`.

Symmetric interpolation on the extremal seeds gives a separate fact:
for `q = e_1+e_2+e_3` a symmetric separator of degree at most `6` exists
through `N = 27` and fails at `N = 28`, while for `q = e_1+e_2+e_3+e_4`
a symmetric separator of degree at most `8` still exists at `N = 37`.
The pair obstruction at `(d,N) = (4,37)` is therefore stronger than the
degree-`8` separator test on that seed.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A | Degree 1, envelope `N ≤ 6d+1`, witness `N = 5` | pass |
| B | BBR scale and witnesses `N = 10, 27, 36` | pass |
| C | Random degree-`d` samples at `N = 8,9,10` still admit joint origin separators of degree `≤ 2d` | pass |

Candidate ceilings with `α < 2` fail Gate B at the recorded witnesses:
already `1.9^4 < 36` and `1.5^4 < 36`.

## Not claimed

No universal `α < 2`. No `ω(log N)` lower bound. No new `N_max` record.
The ceiling on `main` is unchanged.
