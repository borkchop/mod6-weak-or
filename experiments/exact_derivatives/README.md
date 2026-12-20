# Unrestricted derivative degrees and the nonlinear gate

Write `K = o(Z(q))` and `o_a = o(Z(D_a q))` for the minimum degrees of
multilinear origin separators over F₃. The normalized binary derivative is
`D_a q(x) = q(x+a) + q(x) + q(a)`. Only positive shifts, those with
`q(a) = 1`, enter the counts. Write `S_t = {a : q(a) = 1 and o_a ≥ t}`.

## Lane A — WIN

At N = 28 both the symmetric cubic and its rank-two perturbation have
K = 7. They force every degree-7 separator P to vanish on the following
sets by the active-shift reduction.

| Cubic | Positive shifts | S₁₄ | S₁₆ | Classes in S₁₆ |
|---|---:|---:|---:|---|
| sym | 201,334,784 | 201,138,168 | 45,316,440 | weights 7, 11, 17, 21 |
| pert | 134,225,920 | 134,127,612 | 43,178,853 | (7,0), (17,0), (21,0) and all (w,1) with w ≡ 1 mod 4 |

Only **S₁₆** crosses 2K+1 = 15. For sym, S₁₆ has size
`2(C(28,7) + C(28,11))`. For pert it has size
`C(27,7) + C(27,17) + C(27,21) + Σ_{w≡1 mod 4} C(27,w)`.
In each row S₁₄ omits exactly tail weights 1, 5, 23, 27 with special bit
zero for pert, or the corresponding four total weights for sym.
These are vanishing constraints. They do not contradict existence of P.

### Strict scaling

The entries are exact maxima over all positive shifts. The last two columns
count actual shifts above half the dimension. Both sym and pert have K = N/4
at each listed size. The two controls have larger K.

| N | sym | pert | sparse | welch | sym above N/2 | pert above N/2 |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 6 | 11 | 11 | 10 | 0 | 528 |
| 16 | 10 | 15 | 15 | 14 | 1,120 | 8,688 |
| 20 | 13 | 19 | 19 | 18 | 157,320 | 209,988 |
| 24 | 15 | 23 | 23 | 22 | 5,688,544 | 3,588,322 |
| 28 | 16 | 27 | 27 | 26 | 45,322,992 | 56,219,673 |

Sym ties at N = 12. A **single rule** for pert gives the ratios
11/12, 15/16, 19/20, 23/24, 27/28. Shift the distinguished bit and the first
tail bit, e.g. `a = e₀ + e₁`. This is class (1,1) at every size.

For sym at N = 28 the full odd-weight answer is

| Weight or complement | 1 | 3 | 5 | 7 | 9 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| o_a | 10 | 15 | 12 | **16** | 14 | **16** | 14 |

See [degrees.tsv](degrees.tsv) for every class, including sizes, exact
degrees and dual support sizes, and [scaling.tsv](scaling.tsv) for all
threshold counts. The `base` rows certify K. The column `o_ge_16` uses
a fixed threshold, while `o_gt_2Kplus1` uses each row's K.

### Families and shift conventions

* **sym** is e₁+e₂+e₃ on all N bits. Its zeros have weight divisible by
  four. The shift key is the weight w. Split the coordinates into its
  support and complement, in that order.
* **pert** is `sym(x) + b Σᵢ xᵢ` over F₂, where b is the distinguished
  bit and the sum includes b. The added quadratic has polar rank two.
  With b = 1 the value is 1 exactly at tail weights 1 mod 4.
  The shift key (w,y) gives its tail weight and distinguished bit.
  The blocks are the shifted tail, remaining tail and distinguished bit.
  The orbit size is C(N−1,w).
* **sparse** is `i + j + t + ijt`, with two distinguished bits i,j and
  tail parity t. This is a cubic with N−2 cubic monomials. Its shift key
  gives the two bits and the tail parity. Each key covers 2^(N−3) shifts.
* **welch** is a coordinate of the five-bit Welch power lifted by a parity
  map. Form `z = x₀ + x₁T + x₂T² + x₃T³ + tT⁴` in
  F₂[T]/(T⁵+T²+1), with t the parity of all remaining bits. Take the
  constant coordinate of z⁷. This uses no trace or 15-bit experiment.
  The verifier checks the cubic ANF by field arithmetic on all 32 words.
  Each five-bit shift key covers 2^(N−5) shifts.

The last two families only depend on tail parity, so equal keys give
identical derivative functions even across different tail weights. The
verifier still ranges over every **input** tail weight. For sym and pert
the classes use coordinate permutations. The positive even sym shifts
and the pert shifts with y = 0 and w ≡ 2 mod 4 use [PR #34's even-even
law](../unrestricted_derivative_n28/README.md) directly. The perturbation
is unchanged by such shifts and is zero at the shift. These 50 entries
are labelled PR34 and are excluded from the search and replay.

## Why the bounds are unrestricted

For a zero set Z containing 0, the two witnesses are

* P of degree d, equal to the origin delta on Z,
* H of degree N−d, with H(0) = 1 and H zero outside Z.

Then μ(x) = (−1)^|x| H(x) is a pointed measure on Z. Every monomial of
degree below d has zero μ-moment, since after multiplication by H each
term misses at least one bit. Equivalently, H times any separator is the
full-cube origin delta, of degree N. This rules out **all** lower degrees.

[solve.py](solve.py) uses F₃ elimination in increasing degree. It tries
block refinements independently for P and H, stopping when their degrees
sum to N. Smaller blocks allow non-invariant solutions on the original
shift classes. No rank deficiency or failure to find an invariant
separator is used as a lower bound. The final partition option uses
blocks with every layer size invertible modulo three. No group averaging
or completeness assumption is needed to check a returned pair.

In [certificates.jsonl](certificates.jsonl), each P or H is a pair
`[layout, digits]`. Each coarse block has its own list of subblock sizes.
The flattened sizes nᵢ specify a grid of profiles kᵢ = 0,…,nᵢ in
lexicographic order, last index fastest. Digit cₖ is the coefficient of
**each** monomial of profile k, equivalently of ∏ᵢ e_{kᵢ} on the blocks.
Evaluation at profile r gives Σₖ cₖ ∏ᵢ C(rᵢ,kᵢ) in F₃.

[verify.py](verify.py) imports no solver code. It computes evaluations by
adjacent additions and checks that the weighted grid covers 2ᴺ inputs.
For each individual monomial of profile s the contribution from profile
r is μ(r) ∏ᵢ C(nᵢ−sᵢ,rᵢ−sᵢ), with out-of-range binomials zero.
Reversing each grid axis gives the corresponding Pascal transform for
all moments. This includes the constant moment. No division by orbit size
occurs.

### Explicit factored duals and Lean

[DerivativeCrossing.lean](../../Mod6WeakOR/DerivativeCrossing.lean) proves
K = 7 for sym and the degree-16 lower bound and forced vanishing for
**all** shifts of weights 7, 11, 17, 21. For example take the first 11
coordinates for A and the other 17 for B. Split A into X,Y of sizes 3,8.
With e₀ = 1 let

```
T(U) = 1 − e₁(U) + e₂(U) − e₃(U) − e₄(U) + e₆(U)
F    = T(Y) + e₁(X)(−1 + e₁(Y) − e₃(Y)) + e₂(X)
H    = F T(B)
```

F is supported on residues 0,3 of the A-weight and T(B) on residues 0,1
of the B-weight. On these profiles exactly one of x and x+a has weight
divisible by four. Degrees 6+6 give 12. For weight 7 the corresponding
tables have degrees 3+9. Complementing the shift preserves the derivative
because N = 28 is divisible by four.

For pert and the two-bit shift above, H = 1 − x₀ − x₁ over F₃. It is
supported where the two shifted bits agree, a subset of the derivative
zeros. Lean proves the lower bound N−1 for arbitrary N. The numerical pairs
supply all matching upper bounds, the other classes, and K for pert.
The orbit counts and nonlinear example are checked outside Lean.

## Lane B — KILL at K = 7, separate WIN on the high-K control

At N = 28 the minimum o_a is 10 for **both** K = 7 families. Their pointed
duals annihilate all degrees through 8, even through 9. The inherited
even-even classes use the alternating measure on the paired cube from
PR #34. Thus no output G of degree ≤ 8 can normalize at zero and separate
even one positive derivative, regardless of nonlinear input features.
[lane_b.py](lane_b.py) also checks the analogous K+1 exclusion for sym,
pert and sparse at all five sizes.

For the welch control at N = 28 the exact K is 25. Interpret s as a
little-endian mask on the first four bits with zero tail, and put
`U_s = P(x) P(x+s) (1−x_lsb(s))`, where lsb is the least set bit index.
The [explicit certificate](combiner.json) gives the nonzero P values as
triples (head mask, tail weight, F₃ value), and the combiner terms as
(coefficient, list of input masks). The target is a = 4, i.e. e₂.

```
G = U₁ − U₄ − U₁₃ + U₁₄ + U₄ U₁₄
```

All four inputs are active. G(0) = 1 and all 134,217,727 other derivative
zeros have G = 0. Direct Möbius inversion gives degree 25 for P and
**26 = K+1** for G. No affine expression in those same four inputs
has this output. This reaches the requested inclusive cutoff. Here
2K+1 = 51 already exceeds N, so this example gives no improvement in
the low-K regime and no claim of degree strictly below K+1.

## Replay from the repo root

```sh
python3 -B experiments/exact_derivatives/verify.py
python3 -B experiments/exact_derivatives/lane_b.py
lake build
lake env lean Mod6WeakOR/Axioms.lean
```

To regenerate, run `python3 -B experiments/exact_derivatives/solve.py`
and then `python3 -B experiments/exact_derivatives/verify.py --write`.
The standard-library scripts check 220 derivative and 20 base pairs,
reject 720 corruptions (P, H, μ), and separately check the Lean base and
two factored duals with five corruptions. The nonlinear verifier rejects
both a changed P value and a changed product coefficient.
