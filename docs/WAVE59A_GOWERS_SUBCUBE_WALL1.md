# Wave 59A: nonlinear mu6 subcube products versus Wall 1

**Question.** Does the mixed-characteristic function
`g(x) = (-1)^{q(x)} omega^{F(x)}` carry a nonlinear invariant that forces every
degree-`d` mod-6 weak-OR pair to satisfy `N < c * alpha^d` with `alpha < 2`,
or equivalently `d = omega(log N)`?

**Verdict. CLOSED.** The axis-aligned subcube product is a genuine nonlinear
invariant, and it does not split into the Wave 58A residue maps. It is also
equivalent to the degree bound already present in the definition of a weak-OR
pair. The three mechanisms built on that invariant do not produce a finite
upper bound with base `alpha < 2`. The standing record remains
`N <= d * (2^{d+1} + 1)`. No Lean module is added.

The binary convention is the repository convention: `q(0) = 0`, `F(0) = 0`,
and a pair is valid when every nonzero Boolean point has `q(x) != 0` or
`F(x) != 0`. Write `omega = exp(2 pi i / 3)` and
`g(x) = (-1)^{q(x)} omega^{F(x)}` in `mu_6`. Equivalently,
`g(x) = zeta_6^{e(x)}` with `e(x) = 3 q(x) + 2 F(x) (mod 6)` and
`zeta_6 = exp(pi i / 3)`.

Replay:

```sh
python3 experiments/wave59a/run_wave59a.py
python3 scripts/verify_wave59a.py
```

The driver writes `data/wave59a/results.json`. The verifier prints `VERIFIED`
and `TAMPER_REJECTED`.

## The invariant, corrected

On every axis-aligned `(d+1)`-dimensional subcube of `{0,1}^N`,

```
prod_{S subset [d+1]} g(x + sum_{i in S} e_i)^{(-1)^{|S|}} = 1
```

holds in `mu_6`, where the `e_i` are distinct coordinate directions and the
base point has those coordinates equal to `0`. The identity is the
simultaneous vanishing of the `(d+1)`-fold mixed difference of `q` over `F_2`
and of `F` over `F_3`. Because `mu_6` is isomorphic to `Z/2Z x Z/3Z`, the
same identity is the vanishing of the mixed difference of the single exponent
`e` over `Z/6Z`.

That vanishing on every axis-aligned `(d+1)`-cube is equivalent to
`deg_{Z/6Z}(e) <= d`, and therefore to `deg_{F_2}(q) <= d` and
`deg_{F_3}(F) <= d`. Together with `g(0) = 1` and `g(x) != 1` for `x != 0`,
it is equivalent to the degree-`d` weak-OR condition. The reformulation is
exact. It does not add a constraint beyond degree and covering.

Two claims in the wave prompt do not survive the computation.

1. The identity is not a Gowers `U^{d+1}` identity. The Gowers integrand
   averages over arbitrary direction tuples in `F_2^N`, including collisions
   and multi-bit directions. On the `d = 2` symmetric witness at `N = 8`,
   every one of the `14336` axis-aligned Gowers integrands equals `1`, while
   a sample of `3000` arbitrary direction tuples has integrand equal to `1`
   on only a `0.445` fraction. The sampled mean of the integrand has absolute
   value `0.168`, so `||g||_{U^3}` is far from `1`.
2. Linear independence of the directions is not enough. On overlapping
   independent directions the `F_2` cube sum of `q` still vanishes, and the
   `F_3` alternating sum of `F` does not. On `235` overlapping samples for
   the same `d = 2` witness, the `F_2` failure count is `0` and the `F_3`
   failure count is `132`. The mixed product therefore fails on those
   parallelepipeds. The invariant lives on coordinate subcubes.

Wave 58A remains in force for linear duals: reducing `g` modulo `2` or modulo
`1 - omega` still splits the primes. The subcube product does not split,
because a single failed `F_3` difference already moves the product off `1`.
That coupling is real, and it is exactly the coupling already encoded by
asking for low degree over both fields at once.

## Identity checks

| witness | `N` | `d` | weak-OR | axis cubes checked | product failures | `deg_{Z/6Z}(e)` |
|---|---:|---:|---|---:|---:|---:|
| symmetric | 5 | 1 | yes | 80 exhaustive | 0 | 1 |
| symmetric | 8 | 2 | yes | 1792 exhaustive | 0 | 2 |
| symmetric | 12 | 3 | yes | 126720 exhaustive | 0 | 3 |
| symmetric | 12 | 4 | yes | 101376 exhaustive | 0 | 4 |
| symmetric full `W(d)` | 27, 36, 53, 62 | 3, 4, 5, 6 | yes | 700 sampled each | 0 | — |
| squares | 10 | 2 | yes | 15360 exhaustive | 0 | 2 |
| Wave 48 SAT pair | 10 | 2 | yes | 15360 exhaustive | 0 | 2 |

On every origin-anchored cube the anchor value is `1`, and on every shifted
cube every vertex avoids `1`. Both families have alternating product `1`.

Negative controls, all on `N = 8` with the `d = 2` cube order:

- `q = e_3`, `F = 0` fails all `1792` axis 3-cubes. The `Z/6Z` degree is `3`.
- `q = 0`, `F = binom(wt, 3)` fails all `1792` axis 3-cubes. The `Z/6Z` degree is `3`.
- Adding `e_3` to the `d = 2` symmetric witness fails all `1792` axis 3-cubes
  and destroys the cover.

A coefficient change that preserves both the degree and the zero sets, such as
replacing `F = wt` by `F = 2 wt`, leaves the product identity intact. The
identity detects degree, and the covering condition has to be checked
separately.

## Mechanism A: symmetrized cube LP and moment SDP

The local relaxation keeps one `(d+1)`-cube at a time. For `d = 2` the cube
has `8` vertices. Among the `5^8 = 390625` colourings by `mu_6 \ {1}`, exactly
`65105` have alternating product `1`. Among the `6^8 = 1679616` unrestricted
colourings, exactly `279936` have product `1`. Both counts are positive, so a
single cube is easy to colour.

The constant colour `-1` has alternating product `1` on every cube, for every
`d` from `2` to `6`, because the signed sum of `(-1)^{|S|}` over a cube is
`0`. The same constant colour satisfies `Re(-1) = -1 <= 1/2`. The local
relaxation, even after Hamming symmetrization of the colour counts, is
therefore feasible for every `N`. Its maximum `N_SDP(d)` is unbounded, and
the growth base is not a real number below `2`.

A Hamming-scheme pair LP with `c_0 = 1`, `|c_t| <= 1`, and nonnegative
Krawtchouk eigenvalues of the real kernel is feasible for every `N` from `2`
through `20`. Pair correlations do not see a `(d+1)`-linear product. A
level-1 indicator SDP on `N = 2, 3` is likewise feasible, including the cell
`(N, d) = (3, 2)`.

Any sound upper bound must lie above the known constructions. The symmetric
lengths are

| `d` | `W(d)` | `2^d` | `W(d) >= 2^d` |
|---:|---:|---:|---|
| 2 | 8 | 4 | yes |
| 3 | 27 | 8 | yes |
| 4 | 36 | 16 | yes |
| 5 | 53 | 32 | yes |
| 6 | 62 | 64 | no |

For `d = 2, 3, 4, 5` a correct relaxation cannot report `N_SDP(d) < 2^d`.
At `d = 6` the two-block length `66` is still at least `64`. The finite dip
`W(6) = 62` does not give `alpha < 2`.

The cube-product constraints become a bound only when every overlapping cube
is imposed on one global function. That system is the degree-`d` weak-OR
problem itself. Dropping the overlaps returns the unbounded local
relaxation.

**Stall.** The local and pair relaxations are feasible past every tested
`2^d`. The first relaxation that sees the invariant globally is equivalent
to the original covering problem, whose known ceiling still has base `2`.

## Mechanism B: real-part positivity, energy, hypercontractivity

For every sixth root other than `1`, `Re(g) <= 1/2`. The tested witnesses
meet the endpoint:

| witness | `max_{x != 0} Re(g)` | `min_{x != 0} (1 - Re(g))` | mean `1 - Re(g)` | trivial floor |
|---|---:|---:|---:|---:|
| symmetric `d = 2`, `N = 8` | 0.5 | 0.5 | 1.518 | 0.498 |
| squares `d = 2`, `N = 10` | 0.5 | 0.5 | 1.153 | 0.500 |
| symmetric `d = 3`, `N = 12` | 0.5 | 0.5 | 1.141 | 0.500 |

The inequality `mean(1 - Re(g)) >= (1/2)(1 - 2^{-N})` holds for every
function with those real parts, weak-OR or not. It does not constrain `N`.

The real multilinear interpolant of `Re(g)` has degree equal to `N` on every
witness with `N <= 12`:

| witness | interpolant degree of `Re(g)` | Fourier mass above degree `d` | `||Re g||_4 / ||Re g||_2` |
|---|---:|---:|---:|
| symmetric `d = 1`, `N = 5` | 5 | 0.455 | 1.105 |
| symmetric `d = 2`, `N = 8` | 8 | 0.364 | 1.107 |
| symmetric `d = 3`, `N = 12` | 12 | 0.780 | 1.115 |
| symmetric `d = 4`, `N = 12` | 12 | 0.197 | 1.090 |
| squares `d = 2`, `N = 10` | 10 | 0.660 | 1.095 |
| SAT pair `d = 2`, `N = 10` | 10 | 0.307 | 1.108 |

Bonami-Beckner applies to `Re(g)` only after a degree bound. The measured
degree is `N`, so the degree-`d` ceiling `3^{d/2}` is not available. The
measured `L_4/L_2` ratios sit near `1.11`, below even that unused ceiling.
The witnesses are compatible with hypercontractivity; they are not cut by it.

Exact Gowers `U^2` fourth powers are `0.095` at `(d, N) = (1, 5)` and `0.172`
at `(2, 8)`. Sampled `U^{d+1}` integrand means have absolute value between
`0.027` and `0.168` on the six witnesses with `N <= 12`. The bias inequality
`|E g|^{2^{d+1}} <= ||g||_{U^{d+1}}^{2^{d+1}}` is consistent with these
numbers and does not force `N` below `2^d`. Multiplicative energy on the
Boolean group, normalized by `2^{3N}`, is `0.232` for the `d = 2` symmetric
witness and `0.194` for the squares witness. Those values are finite
statistics of individual pairs. They do not locate a threshold.

**Stall.** Real-part positivity is an alphabet constraint, and the analytic
hypotheses that would turn it into a degree bound fail because `g` and
`Re(g)` have interpolant degree `N`.

## Mechanism C: entropy, packing, and exact small thresholds

Shearer's inequality on the axis-aligned `(d+1)`-cubes bounds the entropy of
the set of valid colourings. Each vertex lies in `binom(N, d+1)` such cubes,
and there are `binom(N, d+1) * 2^{N-d-1}` cubes, so the Shearer prefactor is
`2^{N-d-1}`. With at most `5^{2^{d+1}}` local colourings the entropy upper
bound is `2^N log 5`, the same order as the trivial alphabet bound. At
`d = 2`, `N = 8` the ratio of the Shearer bound to the trivial bound is
`1.004`. The bound stays positive for every `N`. It constrains the number of
solutions, and a weak-OR pair needs only one solution.

A packing of disjoint axis-aligned `(d+1)`-cubes contains at most
`2^{N-d-1}` cubes. Packing gives no upper bound on `N`.

CP-SAT on the coefficient encoding decides the following cells. `UNKNOWN`
means the solver reached the time limit.

| `d` | decided SAT | decided UNSAT | timeout |
|---:|---|---|---|
| 1 | `N = 1..5` | `N = 6, 7, 8` | — |
| 2 | `N = 2..8` | — | `N = 9, 10` at 15 s and at 45 s |
| 3 | `N = 3..8` | — | — |

An independent exhaustive enumeration of equal-degree-1 pairs confirms that
the maximum is exactly `5`: every linear pair on `6` coordinates has a
nonempty common zero. That maximum equals `W(1)` and is larger than `2^1`.
The stored squares witness gives a degree-2 pair at `N = 10 > 2^2`, and
`W(3) = 27 > 2^3`. The decided cells therefore contain pairs at or above
`2^d` once the known constructions are included. Solver timeouts are not
nonexistence proofs.

**Stall.** Entropy and packing stay feasible for every `N`. The exact small
thresholds that were decided do not fall below the `2^d` scale of the known
constructions, and the open cells do not supply an asymptotic base.

## Why Wall 1 remains open

The subcube product is the right nonlinear object: it couples `q` and `F`
inside `mu_6`, and it is invisible to the residue maps that closed the linear
`Z[omega]` duals. After the Gowers and overlapping-direction corrections, the
product condition is equivalent to `deg(q) <= d` and `deg(F) <= d`. Every
bound that uses only this reformulation is a bound on weak-OR pairs.

The three mechanisms fail for that reason, in three languages.

1. Local cube distributions and pair-moment relaxations admit the constant
   colour `-1`, so they are feasible for every `N`. A relaxation that imposes
   every overlapping cube is the original problem.
2. `Re(g) <= 1/2` off the origin is true and independent of `N`. The
   interpolant degree of `Re(g)` is `N` on the tested witnesses, so
   Bonami-Beckner and low-degree Gowers inverse theorems do not apply.
3. Shearer entropy and cube packing remain positive at every `N`. Exact
   search recovers pairs with `N >= 2^d` on the range where the constructions
   are known, and leaves the harder cells `UNKNOWN`.

No checked inequality yields `N < c * alpha^d` with `alpha < 2`, and none
yields `d = omega(log N)`.

## Negative controls

`scripts/verify_wave59a.py` recomputes the stored symmetric covers, the
exhaustive axis-cube products on the truncated witnesses and on the squares
pair, the degree-3 controls, the overlapping-direction `F_3` failures, the
interpolant degree of `Re(g)`, the constant-colour product, the Shearer
ratio, the exhaustive `d = 1` threshold, and a Gowers sample, without
importing the driver. It then rejects a degree-raising tamper, a cover
tamper, and the degree-3 control.
