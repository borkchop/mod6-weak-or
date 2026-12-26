# mod6-weak-or

Lean 4 formalizations of results on mod-6 weak-OR pairs.

Authors: Daniel M. Borkhus

## 18+ year broken records

The full scoreboard, with Lean theorem names, branch and pull-request
citations, literature attribution, and the two exponent walls that remain
open, is [`docs/18YR_BROKEN_RECORDS.md`](docs/18YR_BROKEN_RECORDS.md).

The degree `2 · 3^{b−1}` improvement of the 1994 Barrington–Beigel–Rudich
construction is prior art of Bhowmick–Lovett (2014,
[arXiv:1412.4719](https://arxiv.org/abs/1412.4719), Appendix A). It is not
listed below as a new record.

| Record | Baseline | New result | Status |
|---|---|---|---|
| Explicit Tardos–Barrington threshold | Tardos–Barrington 1998, 28 years: degree-`d` representations are impossible for `N ≥ (d+1)(2^{d+1}−1)` | Every degree-`d` weak-OR pair satisfies `N ≤ d·(2^{d+1}+1)`, strictly below that threshold for every `d ≥ 2`. The exponent remains `2^{Θ(d)}`. | Lean on [PR #99](https://github.com/borkchop/mod6-weak-or/pull/99): `Wave24f.weakOR_design_ceiling`, `Wave24f.weakOR_lt_tbThreshold`. |
| Finite `Z/6Z` matching-vector sizes | Grolmusz 2000 and Yekhanin 2008, 18–26 years | `m = 6 → 116` and `m = 16 → 6,188` (1.93× the elementary shell `3,213`, 412× the classical size `15`). Orbit records include `m = 48 → 1,732,985`, `m = 64 → 8,259,888`, `m = 128 → 265,598,656`. | Lean: `MatchingVectorsZ6.exists_mv_m6_M116`, `MatchingVectorsZ6.exists_mv_m16_M6188` on [PR #100](https://github.com/borkchop/mod6-weak-or/pull/100). Orbit table on commit [`5e1227a`](https://github.com/borkchop/mod6-weak-or/commit/5e1227aacab256b0f477bac5a3281bec921fa240). Also [PR #97](https://github.com/borkchop/mod6-weak-or/pull/97). |
| Matching-vector constant | Kutin-type `c = 1/4` (24–26 years); Bhowmick–Lovett 2014 Appendix A, converted in this repository to `c = 3/8` (12 years) | Lean family `QuotientMVLift.mv_liftFamily` with `λ ≥ 19/10`, recorded as `c = 0.475`. The limit `c → 1/2` is checked numerically for small seeds. The Lean theorem `matching_half` is pending push and is not on the remote. | Branch [`claude/muse-quotient-mv-breaker`](https://github.com/borkchop/mod6-weak-or/tree/claude/muse-quotient-mv-breaker), `Mod6WeakOR/QuotientMVLift.lean`. |
| Still open | BBR `O(√N)` (1994) and Tardos–Barrington `Ω(log N)` (1998) | No `o(√N)` upper bound and no `ω(log N)` lower bound. | Open. |

## Paper

The paper is in [`paper/mod6_weak_or.pdf`](paper/mod6_weak_or.pdf), with source [`paper/mod6_weak_or.tex`](paper/mod6_weak_or.tex).

## Setting

A weak-OR pair consists of a polynomial `q` over `Z/2` of degree at most `d`
and a polynomial `F` over `Z/3` of degree at most `d`, both multilinear with
zero constant term, such that no nonempty subset of the points is a common
zero of `q` and `F`. The largest number of points in such a pair is tied to
the degree of representing the OR function by polynomials modulo 6.

That degree lies between `Omega(log n)` (Tardos and Barrington, 1998) and
`O(sqrt n)` (Barrington, Beigel and Rudich, 1994). Closing this gap is open.

## Scoreboard

The tables below record the strongest independently checked finite witnesses
currently stored in this repository, including unmerged branches. A matching-
vector size is a lower bound. A code length is an upper bound on `f_M(N)`.
Full citations, checker output, and the distinction between computational
checks and Lean theorems are in [`docs/RECORDS.md`](docs/RECORDS.md).

### `Z/6Z` matching-vector families

A family of size `M` in dimension `m` is a list of pairs in `(Z/6Z)^m` whose
inner products vanish modulo 6 exactly on the diagonal.

| Range | Best verified sizes | Where checked |
|---|---|---|
| `m = 5..16` | `59, 87, 196, 238, 378, 570, 825, 1,155, 1,573, 2,093, 2,730, 6,188` | Dimensions 5–7 and 16: branch `codex/muse-mv-amplification-breaker` at `39a4360`. Dimensions 8–15: [PR #85](https://github.com/borkchop/mod6-weak-or/pull/85) at `c2b6a4a`. |
| `m = 16..128` | 113 orbit families, including `1,732,985` at `m = 48`, `8,259,888` at `m = 64`, and `265,598,656` at `m = 128` | Same muse branch; checker `scripts/verify_muse_mv.py` |
| Restricted residues | `S = {1,3,4}`: size `49` at `m = 6`. `S = {1,3,4,5}`: size `299` at `m = 12`. | Same muse branch |

The same muse note gives a written argument that the unrestricted
construction reaches constant `1/2` along a sequence of dimensions and
constant at least `3/10 - o(1)` for every sufficiently large dimension, in
the normalization `exp(c (log m)^2 / log log m)`. Ten finite instances of
that construction were checked computationally. The asymptotic statement is
not Lean-formalized.

An earlier verified family of size `4,368` in dimension `16` remains valid
([PR #80](https://github.com/borkchop/mod6-weak-or/pull/80)). The current
best verified size in that dimension is `6,188`.

### Mod-6 weak-OR pairs and code lengths

| Record | Value | Status |
|---|---|---|
| Degree 3 | `N = 27` | Lean theorem `deg3_sym_witness_27` on `main`. [PR #85](https://github.com/borkchop/mod6-weak-or/pull/85) also checked a second symmetric pair on all `2^27` inputs. |
| Degree 4 | `N = 36` | Computational check on PR #85 and [PR #75](https://github.com/borkchop/mod6-weak-or/pull/75) |
| Degree 5 | `N = 53` | Computational check on PR #85 and PR #75 |
| Degree 6 | `N = 66` | Lean theorem `exists_weakORPair_d6_n66` on `main`. The symmetric computational maximum stored on PR #85 is `N = 62`. |
| Degree 7 | `N = 77` | Lean theorem `exists_weakORPair_d7_n77` on `main`, two-block pair `(6, 71)` |
| Degree 8 | `N = 84` | Lean theorem `exists_weakORPair_d8_n84` on `main` |
| `f_18(24)` | `<= 56` | [PR #76](https://github.com/borkchop/mod6-weak-or/pull/76) |
| `f_18(26), ..., f_18(29)` | `<= 106, 107, 108, 109` | [PR #77](https://github.com/borkchop/mod6-weak-or/pull/77) |
| Mod-12 graded witness | `N = 19` | [PR #73](https://github.com/borkchop/mod6-weak-or/pull/73) |

These finite weak-OR pairs do not change the published comparison between
`Omega(log n)` and `O(sqrt n)`. The working map of that comparison is
[`docs/BREAKTHROUGHS_AND_SIEGE_MAP.md`](docs/BREAKTHROUGHS_AND_SIEGE_MAP.md).

## Main results

All theorems below are in the namespace `Mod6Statements`.

* `qLinear_card_le`: a weak-OR pair (`q` over `Z/2`, `F` over `Z/3`, both of
  degree at most `d`, no nonempty common zero) in which `q` is linear has at
  most `6d + 1` points.
* `qLinear_zeroCoeff_card_le` and `qLinear_oneCoeff_card_le`: the two halves
  of that bound. The points where the linear coefficient of `q` is `0` number
  at most `2d`, and the points where it is `1` number at most `4d + 1`.
* `evenCubeOriginIndicator_degree_ge`: any multilinear representation over
  `Z/3` of the origin indicator on the even-weight cube in `m` variables has
  degree at least `floor(m / 2)`.
* `countVector_reduction`: if the points are partitioned into swap classes
  for both `q` and `F`, then the evaluations of `q` and `F` on a subset depend
  only on how many points the subset takes from each class.
* `class_size_cap`: no swap class of a weak-OR pair has size
  `L(a, b) = lcm(P2(a), P3(b))`, where `P2(a)` is the least power of 2 greater
  than `a` and `P3(b)` is the least power of 3 greater than `b`.
* `cube_lemma_P2` and `cube_lemma_P3`: at most `2b` swap classes of a
  weak-OR pair have size at least `P2(a)`, and at most `a` swap classes
  have size at least `P3(b)`.
* `base_N_zero_left` and `base_N_zero_right`: if `q` has degree `0`, a
  weak-OR pair on `n` points has `n <= 2b`; if `F` has degree `0`, it has
  `n <= a`.

### Proved — origin certificates and cubic derivatives

`OriginSeparator.of_weakOR` gives the polynomial $1-F^2$ in degree
at most $2b$. `CoupledEquiv.lt_originDegree_iff_certificate` identifies
strict lower bounds on the origin degree with ternary moment certificates.
`Design.PolarPlane.certificate28` excludes a degree-three partner on 28
variables when every positive cubic derivative has polar rank at most four.
The [proofs and exact tests](GluedOrigin.md) also give a family where
glued zero flats beat every single zero subspace, and a counting limit
on the number of flats needed in the worst case.

`active_shift_reduction` records the exact derivative step: a degree-`K`
origin separator produces a separator of `Z(Q_a)` of degree at most
`2K+1` only when `P(a) ≠ 0`. The degree-`2K` product fails at the shift
itself. On the symmetric cubic at 27 variables the rank-26 derivatives
have origin degree 9 while the rank-two derivatives have origin degree 13,
so high polar rank does not force a large separator degree. See
[the one-step gap](ActiveShiftGap.md).

### Proved — cubic bounds from seven lines

For every binary cubic, `Design.cubic_fano_origin` gives $5N\le28K+17$
for a ternary origin separator of degree $K$. The weak-OR consequence
is $5N\le56b+17$ for ternary degree $b$. An explicit eight-bit cubic
disproves sum-freeness of expensive shifts. The weaker seven-point
condition survives the computational classification at arities 8 through 11.
See [proofs, witness and coverage](GateStrike.md).

### Proved — linear design degree for cubic q

For every binary cubic $q$ with $q(0)=0$ and every $K$ with $8K+3<N$,
`Design.cubic_delta_not_mem` excludes the origin indicator from the ternary
degree-$K$ evaluation column space on $Z(q)$. The theorem
`Design.cubic_linear_design` gives normalized weights of degree
$\lfloor(N-4)/8\rfloor$ for $N\ge4$. For weak-OR pairs with cubic $q$ and
ternary degree $d$, `Design.cubic_weakOR_bound` gives $N\le16d+3$.

[Proof and checks](CubicDesign.md) cover the general degree-$r$ estimate,
designs on small coordinate faces, and exact finite-field tests.

### Proved — limits of local XOR rules

`XorCost.uniform_rule` shows that any single normalized polynomial in the
live mixed differences that works across the constructed weak-OR pairs
must have a monomial of weight at least $d2^d$. The weights charge a
difference indexed by $S$ its degree budget $d-|S|$ before substitution.
[Obstructions and tests](XorObstruction.md) separates this symbolic result
from actual product degrees and unrestricted separator refits.

### Proved — obstructions to embedded certificates

At $N=2^d$ and $d\ge3$, `Embedding.logarithmic_barrier` gives one binary
polynomial whose zeros admit no union of weight layers on disjoint blocks
of ternary origin degree greater than $2d$. `Embedding.support_barrier`
rules out every proper binary zero set of degree at most $d$ for all
block counts passing one finite test simultaneously. A separate paper
estimate shows that $25d$ blocks suffice at $d\ge5$. See the
[proofs and exact search results](EmbeddingBarrier.md) for the quantifiers,
numerical thresholds and nonsymmetric examples.

### Proved — quadratic origin degree

`Embedding.quadratic_origin` gives $o_{\mathbb F_3}(Z(q))\ge\lfloor N/3\rfloor$
for every quadratic binary $q$ with $q(0)=0$. For arbitrary degrees,
`Embedding.minimal_reduction` reduces the lower bound to zero sets
minimal among those containing the origin. See the
[kernel test and proof](EmbeddingBarrier.md#proved-and-checked--the-kernel-one-acid-test).

### Counting engine and quadratic q

* `counting_engine`: if `S` is a set of points containing the origin and
  `F` over `Z/3` of degree at most `d` vanishes on `s XOR t` exactly when
  `s = t`, then `|S| <= sum_{j <= 2d} C(N, j)`.
* `quadratic_exists_vanishing_submodule`: every quadratic `q` over `Z/2` in
  `N` variables vanishes on a subspace of dimension at least `N/2 - 1`.
* `quadratic_q_subspace_card_le`: if a weak-OR pair has quadratic `q`
  vanishing on a `k`-dimensional subspace, then
  `2^k <= sum_{j <= 2d} C(N, j)`.
* `quadratic_weakORPair_card_le_linear`: a weak-OR pair in which `q` has
  degree at most `2` has `N <= 20d + 9`.

### Entropy step

* `card_le_of_pow_two_le_sum_choose`: if
  `2^(N/2 - 1) <= sum_{j <= 2d} C(N, j)`, then `N <= 20d + 9`.
* `le_of_pow_two_le_sum_choose`: in general, if
  `2^m <= sum_{j <= k} C(N, j)`, then `m <= k * (floor(log2 N) + 2)`.
* `quadratic_q_subspace_dim_le_of_weakORPair`: if a weak-OR pair has
  quadratic `q` vanishing on a `k`-dimensional subspace, then
  `k <= 2d * (floor(log2 N) + 2)`.

### Chevalley–Warning for quartics and general degree

Let the binary degree be at most `r` and the ternary degree at most `d`.
The type `Poly` includes the assumption that the value at zero is zero.
For a linear zero subspace of dimension `m`, the budget for extending it is

$$
S_r(m)=\sum_{j=0}^{r-1}(r-j)\binom mj.
$$

`CW.extend_in_complement` restricts one mixed difference per subset of a
basis to a linear complement. The order-$j$ difference has degree at most
$\max(r-j,0)$ and vanishes at the origin. If $S_r(m)<N-m$, Chevalley–Warning
gives a second common zero. Inverting the differences shows that the whole
coset through this point consists of zeros.

`cohen_tal_general` constructs a linear zero subspace at the **least** dimension
$m$ satisfying $N\le m+S_r(m)$. The existing counting engine gives
$m\le k=2d(\lfloor\log_2 N\rfloor+2)$, so `weakORPair_cwSum_bound` gives
$N\le k+S_r(k)$.

* For quartics, `quartic_cwSum` proves $6S_4(m)=m^3+3m^2+14m+24$.
  Thus $6N\le m^3+3m^2+20m+24<(m+3)^3$.
  `quartic_zero_subspace` gives $m>\sqrt[3]{6N}-3$ and
  `quartic_weakORPair_degree_lower` gives
  $d>(\sqrt[3]{6N}-3)/(2(\lfloor\log_2 N\rfloor+2))$.
  The latter lower bound is positive for $N\ge5$.
* For $r\ge3$, put $R=((r-1)!N)^{1/(r-1)}$. Vandermonde's identity gives
  $m+S_r(m)\le\binom{m+r}{r-1}$. Hence `fixed_degree_zero_subspace` gives
  $m>R-r$ and `fixed_degree_weakORPair_degree_lower` gives
  $d>(R-r)/(2(\lfloor\log_2 N\rfloor+2))$.
* For $N\ge(2r)^{r-1}$ the explicit bounds are $m>R/2$ and
  $d>(\ln2/12)R/\ln N$. The two `_asymptotic` theorems express these
  lower bounds for families using Mathlib's big-O notation in reverse.

The separate biased-cubic result in `CubicSkeleton` requires an explicit
`HSBiasedCubicStatement` hypothesis. All the bounds above are unconditional.

## Waves 5 and 6

Seven modules added in Waves 5 and 6. With them, `Mod6WeakOR/Axioms.lean`
checks 463 theorems (407 before these waves, plus 56).

### Proved — three-parity gates

`Design.three_parity_gate` builds a gate of degree `gateBudget N` from three
linear forms, once the derivative has two zero columns, or one zero column
and `4` does not divide `N`. `Design.flat_parity_gate` uses one zero column
at every arity when the column types lie in a coordinate `2`-flat.
`Design.gated_weakOR` then gives `N ≤ 8b + 3` with no factor `2^d`, whenever
every positive derivative admits such a gate. See [FlatWeight.md](FlatWeight.md) for the gate construction.
[Pinning one unit](PolarRankTwoComplete.md) handles rank two and
[pinning two units](GluedOrigin.md) handles positive rank at most four
for `N ≥ 26`, including `28` and `32`.

### Proved — disjoint monomials, no translate product

If every monomial in the algebraic normal form meets a coordinate set `C`,
`Design.cover_separator` gives `N ≤ K + |C|` for an origin separator of
degree `K`. For the sum of pairwise disjoint degree-`d` monomials
(`d ≥ 1`) this gives `(d - 1) * N ≤ d * K`, and a weak-OR pair on the same
polynomial satisfies `(d - 1) * N ≤ 2 * d * b`. For `d ≥ 2` these are
`N ≤ 2K` and `N ≤ 4b`; for quartic blocks, `3N ≤ 4K` and `3N ≤ 8b`. The
factor `2^{d-1}` from `flat_weight` does not appear. The bound applies to
sums of disjoint monomials. An arbitrary quartic still uses
`11N ≤ 120K + 49`.

### Proved — quadratic blocks

The degree-2 part of a quadratic is a graph. `Design.clique_gate_exact`
gives gate degree exactly 6 for the all-pairs clique on `N` bits,
`8 ≤ N ≤ 17`, so the origin degree is `N-6`. A matching on `2r` bits has
gate degree at most `r` and origin degree at least `r`. On 11 bits every
linear form and every one-product quadratic that vanishes at a coordinate
vector has gate degree at most 6. A uniform `γ ≤ 6` for every quadratic on
11 bits is still open. See [QuadBlocks.md](Mod6WeakOR/QuadBlocks.md).

### Proved — cubic derivatives at arbitrary polar rank

For a cubic, each derivative `Q_a` has `a` in its radical and `Q_a(a) = 0`,
so its polar rank is even and at most `2 * ((N - 1) / 2)`
(`Design.deriv_polar_rank_even`, `Design.deriv_polar_rank_le`). On twelve
bits that ceiling is `10` (`Design.deriv_polar_rank_at_twelve`). Each pair
of coordinates appears in `0` or `4` of the seven derivatives
(`Design.fano_pair_multiplicity`). A costly derivative needs more than
`gateBudget N` live coordinates (`Design.costly_live_coords`). Full Fano
exclusion at high polar rank is still open.

### Proved — quartic origin degree on few variables

Every binary quartic on `M ≤ 20` variables has origin degree at least
`⌊M / 7⌋` (`quartic_small_seventh`), and a quartic weak-OR pair on
`M ≤ 20` satisfies `M ≤ 14b + 6` (`quartic_weakOR_seventh`). The symmetric
quartic `e₁ + e₄` has origin degree at least `⌊M / 8⌋` for every `M`
(`e1e4_origin_ge_eighth`), and a weak-OR pair with `e₁ + e₄` satisfies
`M ≤ 16b + 7` (`e1e4_weakOR_eighth`).

### Proved — unrestricted hard shifts at `N = 28`

For `q = e₁+e₂+e₃` and the weight-`2` shift, the unrestricted origin degree
of the derivative is at least `14`
(`e1e2e3_weightTwo_deriv_originDegree_ge_fourteen`). The hard-shift set
`S = {a : q(a)=1 and o(Z(D_a q)) ≥ 14}` is therefore nonempty
(`e1e2e3_unrestricted_hardShift_nonempty_N28`). The bound is the unrestricted
degree: it does not average over `S_A × S_B`. Exact checks, including the
`14`-cube dual, are in
[`experiments/unrestricted_derivative_n28/`](experiments/unrestricted_derivative_n28/README.md).
A degree-`7` separator is forced to vanish only when the unrestricted
derivative degree exceeds `2·7+1 = 15`. The weight-`2` value `14` meets the
threshold `14` and stays below that stronger cut.

### Proved — crossing the degree-15 derivative threshold

At N = 28, `DerivativeCrossing.base_degree` proves K = 7 for e₁+e₂+e₃.
Every shift of weight 7, 11, 17 or 21 has derivative origin degree at least
16 and forces every degree-7 origin separator to vanish there.
Matching numerical certificates give exactly 16 on these 45,316,440
shifts and at most 15 on every other positive shift.
For the rank-two perturbation obtained by adding x₀ times total parity,
`DerivativeCrossing.perturbed_hard` gives degree at least N−1 for a shift
of x₀ and one other bit. Both families exclude **every** degree-8
derivative separator at positive shifts at N = 28. See the [exact tables
and nonlinear gate](experiments/exact_derivatives/README.md) for scaling,
the separate high-K example, and independent replay.

### Proved — adjoining the crossing shifts still gives degree 7

At N = 28, a single polynomial separates the union of both enlarged sets
Z(q) ∪ S₁₆(q) for the symmetric cubic and its rank-two perturbation.
It is `(1 − x₀)(1 − (2e₂ + e₃)²)` over F₃. Each enlarged set and their
union have unrestricted origin degree exactly 7. Consequently every
measure supported on the union with zero moments through degree 7 has
zero origin mass. See [the proof](Mod6WeakOR/EnlargedSeparatorN28.lean)
and [exact orbit checks](experiments/enlarged_n28/README.md).

### Proved — the degree-six gate for cubic extensions

At 28 inputs, every cubic agreeing with e₁+e₂+e₃ on any binary linear
hyperplane has unrestricted origin degree at least 7. On a coordinate
hyperplane the result is exactly 7 for all 2^379 choices of the free
coefficients. The proof puts a subspace inside Z(q) ∪ S₁₄ and constructs
a pointed ternary dual there. It also excludes degree-six separators for
several families with quadratic restrictions. See the
[family bounds, scaling and independent checks](experiments/quadratic_extensions/README.md).
The case of arbitrary cubics remains open.

### Checked — coefficient-correlation combiner

The combination `G_c = Σ_a c_a P(x) P(x+a) (1-x_{i(a)})` is an origin
separator of `Z(q)` whenever it is nonzero at the origin, because every
term contains the factor `P(x)`. It separates a derivative only on a
common-derivative class, or on the intersection of the participating
derivative zero sets. On `e₁+e₂+e₃` at `N = 12..16` those classes have
size at most `2`, and the class combination stays at degree `2K+1`.
Unrestricted cancellation reaches degree `K+1` on the recovered rows and
does not separate the participating derivatives. See
[experiments/coeff_correlation/README.md](experiments/coeff_correlation/README.md).

### Checked — recursive glued-flat measures

`OriginSeparator.Certificate.combination` glues `F₃` dual measures with
explicit coefficients, so overlapping supports cancel in `F₃`. The
derivative separator requires `P(a) ≠ 0`. On `e₁+e₂+e₃` at `N = 27`,
weight-1 shifts have polar rank `26` and derivative origin degree `9`,
while weight-2 shifts have polar rank `2` and derivative origin degree
`13`. See [RecursiveGlued.md](RecursiveGlued.md).

### Proved — symmetric quartic ratio

`σ₁ + σ₄` has origin degree exactly `2` for every `M` with `7 ≤ M ≤ 14`
(`symQuartic_origin_degree_eq_two`). At fourteen variables the ratio
`2/14 = 1/7` is strictly below the ratio `2/10` of the minimal quartic on
ten variables (`symQuartic_fourteen`).

## Files

* `Mod6WeakOR/Basic.lean`: definitions (`Poly`, `eval`, `WeakORPair`,
  `SwapInvariant`, `IsClassPartition`, `nextPow`, `L`).
* `Mod6WeakOR/CountVector.lean`: helper lemmas and `countVector_reduction`.
* `Mod6WeakOR/ClassCap.lean`: `class_size_cap`.
* `Mod6WeakOR/EvenCube.lean`: `IsLinear`,
  `RepresentsEvenCubeOriginIndicator`, the indicator degree lemmas and
  `evenCubeOriginIndicator_degree_ge`.
* `Mod6WeakOR/CubeLemmas.lean`: helper lemmas, `cube_lemma_P2`,
  `cube_lemma_P3`, `base_N_zero_left` and `base_N_zero_right`.
* `Mod6WeakOR/QLinear.lean`: the coefficients of `1 - F^2` and the three
  q-linear theorems.
* `Mod6WeakOR/Sections6to9.lean`: block-restriction and supporting lemmas.
* `Mod6WeakOR/CountingEngine.lean`: `counting_engine` and
  `quadratic_q_subspace_card_le`.
* `Mod6WeakOR/QuadraticBound.lean`: the associated bilinear form,
  `quadratic_exists_vanishing_submodule` and `quadratic_weakORPair_card_le`.
* `Mod6WeakOR/EntropyStep.lean`: `card_le_of_pow_two_le_sum_choose` and
  `quadratic_weakORPair_card_le_linear`.
* `Mod6WeakOR/EntropyGeneral.lean`: `le_of_pow_two_le_sum_choose` and
  `quadratic_q_subspace_dim_le_of_weakORPair`.
* `Mod6WeakOR/CohenTalCubic.lean`, `CohenTalSharp.lean` and `CubicSkeleton.lean`:
  cubic bounds, the subspace induction and the general counting corollary.
* `Mod6WeakOR/ChevalleySum.lean`: exact degree sum and its arithmetic estimates.
* `Mod6WeakOR/CohenTalGeneral.lean`: mixed differences and the complement extension.
* `Mod6WeakOR/DegreeBounds.lean`: integer, real and asymptotic lower bounds.
* `Mod6WeakOR/CubicDesign.lean` proves the translation, design and weak-OR bounds.
* `Mod6WeakOR/XorObstruction.lean` proves the weighted bound and constructs its weak-pair witnesses.
* `Mod6WeakOR/EmbeddingBarrier.lean` proves the projection and counting bounds.
* `Mod6WeakOR/BiasedBarrier.lean` proves the same-degree and density obstructions.
* `Mod6WeakOR/SupportRank.lean` uses the support size to sharpen the count.
* `Mod6WeakOR/KernelAcid.lean` proves the quadratic origin bound and minimality reduction.
* `Mod6WeakOR/GateDual.lean` proves complementary degrees and ternary duality.
* `Mod6WeakOR/CubicGate.lean` proves the radical, line and Fano implications.
* `Mod6WeakOR/BadLine.lean` verifies the eight-bit counterexample.
* `Mod6WeakOR/FanoWeight.lean` proves the unconditional seven-line bound.
* `Mod6WeakOR/GateTransfer.lean` gives the conditional transfer and transverse-period bound.
* `Mod6WeakOR/FanoFour.lean` proves the three-parity gate and the degree-blind quarter bound.
* `Mod6WeakOR/BlockSep.lean` proves the monomial-support cover bound and the linear bound for disjoint degree-`d` monomials.
* `Mod6WeakOR/QuadBlocks.lean` proves the exact clique gate degree, matching bounds and the 11-bit linear and one-product bounds.
* `Mod6WeakOR/FanoRank.lean` proves the coordinate laws of cubic derivatives at arbitrary polar rank.
* `Mod6WeakOR/QuarticLinear.lean` proves origin degree at least `⌊M / 7⌋` for every quartic on `M ≤ 20`.
* `Mod6WeakOR/QuarticEighth.lean` proves origin degree at least `⌊M / 8⌋` for `e₁ + e₄` at every `M`.
* `Mod6WeakOR/SymQuartic.lean` proves that `σ₁ + σ₄` has origin degree exactly `2` for `7 ≤ M ≤ 14`.
* `Mod6WeakOR/Axioms.lean`: prints the axioms used by the main theorems.

## Build

Requires [elan](https://github.com/leanprover/elan). The Lean toolchain is
pinned in `lean-toolchain`.

```
lake exe cache get
lake build
```

## Pinned versions

* Lean: `leanprover/lean4:v4.37.0`
* Mathlib: tag `v4.37.0`, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
  (see `lake-manifest.json`)

## Axiom check

```
lake env lean Mod6WeakOR/Axioms.lean
```

Every theorem should report exactly
`[propext, Classical.choice, Quot.sound]`. There are 718 such checks.

The sources contain no `sorry` or `native_decide`.

## License

Apache License 2.0. See `LICENSE`.

## Cloud wave2a (894f7d4)

### Weight-layer origin degree

* `weightMultiple_origin_degree_ge`: over `ZMod 3`, the origin indicator
  on sets of cardinality divisible by `m` has degree at least
  `floor(N / m)`.
* `weightMultiple_origin_degree_le`: the same indicator has degree at
  most `(N + 1) - m`.
* `choose_pow3_decomp`: Lucas's theorem at scale `3^a`,
  `C(3^a α + β, 3^a s + c) ≡ C(α, s) C(β, c) (mod 3)` for
  `β, c < 3^a`.
* `choose_pow3_middle`: `C(3^a, j) ≡ 0 (mod 3)` for `0 < j < 3^a`,
  so a symmetric polynomial of degree `< 3^a` cannot separate weight
  `3^a` from the origin.
* `fullWeight_origin_degree_eq`: the origin indicator of
  `{∅, univ}` has degree exactly `1`.

The experiments in `experiments/decision.tsv` show these bounds are
sharp in complementary regimes: equality with `floor(N / m)` whenever
`3` does not divide `m`, and equality with `(N + 1) - m` when `m` is a
power of `3`. On the BBR layers `m = 2^s` the resulting pair degree is
`Θ(√N)`, not a break of `Ω(log N)`.


## Cloud wave2c (e878709)

* `qLinear_card_le_sharp`: the same hypothesis gives the sharp bound
  `N ≤ 4d + 1`. A linear parity on `s` coordinates with `f` free coordinates
  has separator degree `K ≥ f + ⌊s/2⌋` (`linearParity_separator_degree_ge`),
  hence `N ≤ 2K + 1` (`linearParity_card_le`). Since `1 - F²` is a separator
  of degree at most `2d`, `K ≤ 2d` and `N ≤ 4d + 1`. Equality holds for the
  pure parity on `2K + 1` coordinates.
* `Mod6WeakOR/SharpLinear.lean`: sharp linear separator degree
  `f + floor(s/2)` and `qLinear_card_le_sharp` (`N ≤ 4d + 1`).

## Cloud wave3c (f7f641e)

* `Mod6WeakOR/Wave3Symmetric.lean`: the diagonal regime `r = d`.

## Wave 3: symmetric regime

Neither attack improves the `Ω(log N)` lower bound to `ω(log N)`.

* `elemSym4_coordinate_degree_stays`: `e₄` stays degree 4 on every coordinate
  subcube of width at least 4.
* `elemSym4_first_moment_at_two` and `elemSym4_first_moment_at_three`: a
  random restriction has expected surviving degree-4 monomials `< 1` at
  expected width 2, and `≥ 1` at expected width 3 for every `N ≥ 7`.
* `ct_budget_dim_le` and `ct_scale_degree_one_survives`: on the scale
  `N = d · 2^d`, the Cohen–Tal budget only reaches dimension `d + 1`, and
  `2^{d+1}` still fits in the degree-`≤ 2` monomial span. Separator degree 1
  is not ruled out. `ct_scale_entropy_allows_one` is the same fact in the
  form of the entropy step.
* `axKatz_exponent_exceeds_subspace_budget`: the Ax–Katz exponent on that
  scale is `2^d - 1`, not a subspace dimension.
  `density_not_difference_closed` is a zero set of size 8 that is not closed
  under symmetric difference.
* `blockBudget_quadratic_threshold`: `20d + 10` blocks, one past
  `quadratic_weakORPair_card_le_linear`, cost more than `d · 2^d` variables.
  The binomial lower bound is at least `19^d`.
* `matching_weakOR_of_le_five`, `matching_fails_of_ge_six`,
  `matching10_degree_lt_sqrt`: the disjoint-pair polynomial is a weak-OR pair
  for at most five pairs. At `N = 10`, `max(deg q, o_{F3}) ≤ 2 < √10`.
  It is not symmetric and not linear. Six or more pairs have a nonempty
  common zero, so the pattern is not an `o(√N)` family.

## Cloud wave3b (78f1709)

* `Mod6WeakOR/CubicConstant.lean`: zero-union blocks of a cubic.
  `e₁ + e₂ + e₃` has `K = ⌊N / 4⌋`, so `N ≤ 4K + 3` is sharp, and a
  full-quadratic-part cubic on 7 points whose triple coefficients sum to `0`
  has two blocks.

## Cloud wave3e (273f4ac)

* `Mod6WeakOR/RMMinimal.lean`: the binomial identity
  `∑_k C(t,k) C(w,k) = C(t+w, t)`.
* `Mod6WeakOR/EvenCubeSharp.lean`: sharp even-cube degree on the Kummer
  half-dimensions, the coordinate-subcube degree bound, and the degree-`2`
  witness on the weight-mod-`4` support in seven variables.

## Reed-Muller minimal supports

For `S ⊆ {0,1}^M` containing the origin, `o_F3(S)` is the least degree of a
multilinear polynomial over `Z/3` with value `1` at the origin and value `0`
on every other point of `S`.  Minimum-weight codewords of `RM(d, M)` through
the origin are kernels of `d` independent linear forms.  The `d = 1` case is
the even-weight hyperplane.

* `evenCubeOriginIndicator_degree_eq`: when `t = ⌊m / 2⌋` equals `1` or
  `3^a - 1` and `m` is `2t` or `2t + 1`, the symmetric polynomial with
  coefficients `C(t, k) mod 3` represents the even-cube origin indicator in
  degree `t`.  Together with `evenCubeOriginIndicator_degree_ge`, the degree
  is exactly `⌊m / 2⌋`.
* `coordinateSubcube_degree_ge`: a coordinate subcube through the origin
  inside the indicator set forces the degree to be at least the subcube
  dimension.
* `modFourSeven_origin_degree_le_two`: on seven coordinates, every set whose
  cardinality is `0` or `1` modulo `4` is killed by that same degree-`2`
  polynomial (value `1` only at the origin).  This set is the support of
  `1 + ∑_{i<j} x_i x_j` over `F₂`.  It is a minimal codeword of `RM(2, 7)`,
  of weight `64`, and its origin degree is at most `2 = ⌊7 / 3⌋`.

An exhaustive scan of all `2^28` quadratics on seven variables
(`scripts/m7_quadratic_scan.cpp`) finds exactly eight supports with
`o_F3 ≤ 2`, all of weight `64`, and none with `o_F3 ≤ 1`.  Seven of them are
the complete graph on six coordinates plus a linear term on the remaining
coordinate; the eighth is the all-pairs polynomial above.  Every
codimension-`2` flat on seven variables has `o_F3 ≥ 3` by the closed form
`f + ⌊a/2⌋ + ⌊b/2⌋ + ⌊c/2⌋ + δ` checked in
`scripts/rm_minimal_census.py`.  So at `M = 7` the minimal codewords of
least `o_F3 / M` are not the minimum-weight flats.  For `M ≤ 6` the same
scan finds that the minimum agrees with that flat formula, which is at least
`⌊M / 3⌋`.

## Trace cubics

`Tr(x^3)` is quadratic over `F₂`, while `Tr(x^7)` is cubic. On the
eight-bit model, `trace7m8_originDegree_ge_four` gives unrestricted origin
degree at least `4`, and `trace7m8_certificate` gives the matching
degree-`3` dual. `originDegree_le_arity` and
`not_hard_shift_of_arity_lt` show that the hard-shift threshold is
impossible once `2K+2` exceeds the arity. The exact tables, separators and
duals are in [`experiments/trace_cubic_gate/README.md`](experiments/trace_cubic_gate/README.md).
