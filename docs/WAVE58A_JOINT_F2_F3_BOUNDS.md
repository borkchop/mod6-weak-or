# Wave 58A: joint F2 x F3 bounds for Wall 1

**Question.** Can a genuinely joint F2 x F3 mechanism prove that every degree-`d`
mod-6 weak-OR pair satisfies `N < c * alpha^d` with `alpha < 2`, or equivalently
push the Tardos-Barrington exponent off base 2?

**Verdict.** No such certificate was found. All three mechanisms stall at the
base-2 wall. The standing record remains the Wave 24F ceiling
`N <= d * (2^{d+1} + 1)`. No Lean module is added.

The binary convention is the repository convention: `q(0) = 0`, `F(0) = 0`, and
a pair is valid when every nonzero Boolean point has `q(x) != 0` or `F(x) != 0`.

Replay:

```sh
python3 scripts/wave58a_run.py
python3 scripts/wave58a_verify.py
```

The driver writes `data/wave58a/results.json`. The verifier prints `VERIFIED`
and `TAMPER_REJECTED`.

## What was already closed

Large-support F3 character duals do not see the F2 degree bound. McEliece
divisibility of the Walsh spectrum is 2-adic and disappears modulo 3. Bounded
integer duals reduce modulo 3 to ordinary F3 duals. Those collapses are the
reason a joint test has to keep both primes visible at once.

## Mechanism A: F2-gated F3 evaluation rank

Restrict the F3 monomial evaluation matrix of degree at most `d`, and of degree
at most `2d`, to the exact zero set `Z(q) = {x : q(x) = 0}`. The gate is the F2
equation `q(x) = 0`. The matrix entries and the rank are over F3. This is not a
pure F3 dual: the rows are selected by `q`. It is also not a pure F2 test: the
quantity measured is the F3 Hilbert function of that zero set.

The comparison baseline is a uniformly random set of the same cardinality,
together with the trivial cube size `2^d`.

**CHECKED.** 150 instances, degrees `d = 2,3,4,5`.

| family | mean rank gap versus a random set of equal size |
|---|---:|
| random degree-`d` | -0.03 |
| degree `d+1` control | 0.00 |
| monomial / product of linear forms | -1.00 |
| symmetric `e1+...+ed` | -4.80 |
| symmetric plus perturbation | -1.25 |

Random degree-`d` zero sets have the same F3 evaluation rank as random sets of
equal size, up to a difference of at most 1. The F2 degree bound does not force
a tighter Hilbert function on a typical zero set.

The structured families do change the rank, and the change goes the wrong way
for a lower bound. A rank deficit means more F3-linear dependence on `Z(q)`.
On the symmetric cubic at `N = 9`, the degree-3 rank is `94`, against `130` for
a random set of the same size, and the F3 origin degree is `2`. Extra
dependence makes a separator easier, not harder.

Some individual polynomials are hard for the separator relaxation. The
quadratic monomial at `N = 8` and `N = 10` has F3 origin degree greater than
`5`, so it has no degree-2 partner. That is a statement about one `q`. Other
degree-2 pairs exist at those lengths: the symmetric scan gives `W(2) = 8`,
and the design ceiling is `18`. A lower bound on `N_max(d)` has to rule out
every pair, not the hardest zero set.

The only uniform way this rank computation recovers a bound is the classical
one: a large zero set, or a contained cube, forces the origin row into the
span once the degree-`<= 2d` monomial space is smaller than the cube. That
argument is the counting engine already in the repository, and its base is 2.

**Stall.** The F2 gate does not produce an F3 Hilbert-function gap beyond
cardinality, except on structured families where the gap lowers the origin
degree.

## Mechanism B: full-cube character in Z[omega]

The combined function is evaluated on the whole cube `{0,1}^N`, not on
`Z(q) \ {0}`:

```
g(x) = (-1)^{q(x)} * omega^{F(x)}    in Z[omega],    omega = exp(2 pi i / 3).
```

Then `g(0) = 1`, and `g(x) != 1` for every `x != 0` if and only if the pair is
weak-OR. The image of `g` is the sixth roots of unity, so `Z[zeta_6] = Z[omega]`.

Two residue maps split the primes.

- The prime `2` is inert in `Z[omega]`, and `Z[omega]/(2) = F4`. Modulo 2 one
  has `(-1)^{q(x)} = 1`, so `g(x) = omega^{F(x)}` in F4. The residue sees `F`
  and does not see `q`.
- The prime `3` ramifies, with uniformizer `1 - omega` and residue field F3.
  One has `omega = 1` modulo `1 - omega`, so `g(x) = (-1)^{q(x)}` modulo
  `1 - omega`. The residue sees `q` and does not see `F`.

**CHECKED.** On every tested pair, including the symmetric witnesses at
`(d,N) = (2,8), (3,12), (4,12)`, both collapses hold on the full cube, the
residue modulo `1 - omega` is unchanged when `F` is replaced by a constant,
and the residue modulo `2` is unchanged when `q` is replaced by a constant.
The sixth-root filter

```
6 * #{x : g(x) = 1} = sum_{j=0}^5 sum_x g(x)^j
```

returns `1` on each valid witness and returns `1` plus the number of nonempty
common zeros on invalid controls.

The power sums separate the same way:

- `sum g^3 = sum (-1)^q`, the ordinary Walsh bias of `q`;
- `sum g^2` and `sum g^4` are F3 character sums of `F` alone;
- `sum g` and `sum g^5` are the joint sums.

On the witnesses the Walsh bias has 2-valuation at least the McEliece weight
divisibility `floor((N-1)/d)`: valuation `4` against `3` at `(2,8)`, valuation
`6` against `3` at `(3,12)`, valuation `3` against `2` at `(4,12)`. That
divisibility is exactly the information that survives modulo `1 - omega`, and
it is invisible modulo `2`.

### Norm-bounded duals

A linear dual in `Z[omega]` is a degree-`<= d` polynomial `lambda` with
coefficients in `Z[omega]`, paired against `g` by `sum_x g(x) lambda(x)`.
Because `Z[omega]` is recovered from its residues modulo `2` and modulo
`1 - omega`, the pairing is recovered from those two residues.

**CHECKED.** For `d = 3,4` and `N = 6,7`, every sampled pairing with
coefficient norm bound `B` in `{1,2,4,8}` matched both reductions. After the
reduction modulo `1 - omega`, the pairing depends on `q` only. After the
reduction modulo `2`, it depends on `F` only. A linear moment constraint in
`Z[omega]` therefore splits into a 2-adic Walsh constraint and a 3-adic
character constraint. The minimal norm `B` does not open a joint bound: the
linear dual never sees the product `(-1)^q * omega^F` as a coupled object.

The nonlinear detector `1_{g(x)=1}` does couple the two factors. Its
multilinear interpolant on the cube has degree comparable to `N`, and the
maximum coefficient norm grows on the tested range:

| `d` | `N = 8` | `N = 10` | `N = 12` |
|---:|---:|---:|---:|
| 3 | 64 | 169 | 841 |
| 4 | 16 | 225 | 1369 |

The character `g` itself likewise has interpolant degree `N` on these random
low-degree samples. Low F2 degree and low F3 degree do not make `g` a
low-degree function over `Z[omega]`. A norm-bounded joint dual of degree tied
to `d` therefore does not control the common-zero indicator.

**Stall.** Linear `Z[omega]` duals collapse to single-prime bounds. The
coupled indicator has degree and coefficient norm growing with `N`, not with
a base `alpha < 2` in the degree.

## Mechanism C: structured search against the `2^d` scale

The exact symmetric lengths were recomputed by exhaustive enumeration of the
ternary coefficients and the binary elementary masks.

| `d` | `W(d)` | `2^d` | `W(d) >= 2^d` |
|---:|---:|---:|---|
| 1 | 5 | 2 | yes |
| 2 | 8 | 4 | yes |
| 3 | 27 | 8 | yes |
| 4 | 36 | 16 | yes |
| 5 | 53 | 32 | yes |
| 6 | 62 | 64 | no |

So for `d = 2,3,4,5` an explicit equal-degree pair already has `N >= 2^d`.
A claimed bound `N < 2^d` is false on that range. An asymptotic bound
`N < c * alpha^d` with `alpha < 2` remains possible only with a large constant,
and nothing in this wave supplies the constant or the base.

Structured partner search was run for random polynomials, symmetric sums,
monomials, products of linear forms, and symmetric perturbations, at `d = 3`
and `d = 4`. Local search found witnesses, and Glucose confirmed several
fixed-`q` instances, including a random cubic at `N = 8` and a degree-4
monomial at `N = 8`. Those lengths meet or pass `2^d` for `d = 3` and reach
half of `2^4` for the monomial at `d = 4`.

Search failure is not a nonexistence proof. The symmetric cubic at `N = 12`
was missed by local search even though `W(3) = 27`. SAT calls that exceeded
the 12 second limit are recorded as `UNKNOWN`. No instance in this wave
returned `UNSAT`. The search therefore does not locate a threshold growing
slower than `2^d`, and it does not contradict the symmetric witnesses.

**Stall.** Explicit pairs already saturate `N >= 2^d` for `2 <= d <= 5`. The
incomplete searches found no obstruction that would force a smaller base.

## Obstruction that survives

The three mechanisms fail for one structural reason, visible in three
languages.

1. Restricting an F3 evaluation matrix to `Z(q)` measures the F3 Hilbert
   function of an F2-defined set. For typical `q` that Hilbert function is the
   Hilbert function of a random set of the same size. The F2 degree bound
   constrains cardinality and the existence of large zero subspaces; both
   routes are already base 2.
2. The character `g` on the full cube couples the two fields, but every linear
   dual in `Z[omega]` splits across the inert prime `2` and the ramified prime
   `1 - omega`. Modulo `1 - omega` one sees only the Walsh sign of `q`.
   Modulo `2` one sees only `omega^F`. McEliece stays on the 2-adic side and
   the F3 degree stays on the 3-adic side.
3. The first nonlinear joint object, the indicator of `g(x) = 1`, is a
   full-cube function whose interpolant degree tracks `N`. Bounding its
   coefficient norm does not give `N < c * alpha^d` with `alpha < 2` at
   `d = 3,4`.

A later joint attack has to use a nonlinear invariant of `g` that remains
low-complexity when both `deg_F2(q) <= d` and `deg_F3(F) <= d`, and that does
not reduce to either residue field. Linear moments, evaluation ranks, and
bounded-norm `Z[omega]` duals do not have that property.

## Negative controls

`scripts/wave58a_verify.py` recomputes the character witnesses on the full
cube, the two collapses, the sixth-root count, the symmetric lengths `W(d)`,
and one gated evaluation rank, without importing the driver. It then rejects
a corrupted F3 coefficient, a truncated binary support, a false claim that
the `W(3)` witness still covers `N = 28`, a rank off by one, a zero partner,
and a broken residue identity.
