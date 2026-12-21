# Matching vectors modulo six

All logarithms are natural. A certificate gives a lower bound on family size.
Only the explicitly specified filter and orbit search spaces are optimized.
No global finite optimum or literature priority is claimed.

## Main findings

* The translated coordinate orbits beat both PR #69 baselines in **all 113 dimensions from 16 through 128**. They reach **1,732,985 at 48** and **265,598,656 at 128**.
* Among the two-factor products tested at 48, the original full bases give 17,052. Restricting the supplied dimension-eight base and crossing it with the entire 196-point base gives **28,812**. Replacing one or both factors by independent label sets gives **30,184** and **30,625**. Splitting the two prime tests between a lifted seven-symbol alphabet and a pair-incidence family gives **55,272**. All of these tensor sizes are below the elementary shell at 48.
* The closed set `{1,3,4}` reaches **49 at 6** and **169 at 12**. Allowing 5 as well reaches **299 at 12**. Repeated bilinear OR gives polynomial growth. A mixed lift has a local increase in the exponent, followed by a decrease.
* For unrestricted output residues, the weak-OR construction below gives normalized coefficient **1/2 along a sequence** and **at least 3/10 − o(1) for every sufficiently large budget**. The gain comes from the ternary test and alphabet choice. The small gadget provides the alphabet and an optional extra factor. Its fixed size contributes no leading-order gain.

## Verification and scope

The eight supplied JSONs are in [bases](../experiments/muse_mv/bases). All eight pass direct checks. The two files labeled nonsymmetric at 7 and 8 reproduce the same Gram matrices as their symmetric counterparts. The table uses the original source dimension as the key.

| [PR #69](https://github.com/borkchop/mod6-weak-or/pull/69) | size | Gram ranks mod 2 and 3 | compressed dimension |
|---:|---:|---:|---:|
|9|238|8, 8|8|
|10|378|9, 9|9|
|11|570|10, 10|10|
|12|825|11, 11|11|
|13|1,155|12, 12|12|
|14|1,573|13, 13|13|

The verifier reconstructs the two original patterns in order, compares them to
the source JSON when supplied, factors the Gram modulo each prime, pads to
the larger rank and combines the factors by CRT. The entire mod-six matrix
is compared after compression. The comparison was run against commit
`a6cfa0be3293bdd3a46b2b176554c857e6d16936`. The 35-point
[PR #75](https://github.com/borkchop/mod6-weak-or/pull/75) seed is from
`b24c52adf1588b6521d733c082a1752ca75fcb20`.

The [standalone verifier](../scripts/verify_muse_mv.py) never calls the C++ solver.
It checks every ordered pair either individually or by an exhaustive partition
with exact integer multiplicities. It checks diagonals separately. Direct
matrix passes were run on every base, compressed family, restricted seed,
derived input, every dimension 16–24, and the selected products listed in
the reproduction commands. Larger results use the exact partitions below.
For instance the family at 128 has over 70 quadrillion ordered pairs.
There is no random sampling. Tamper checks include duplicate rows, changed
marks, duplicated orbits, invalid filters, altered weak-OR values, and
separate changes to both ranks and the claimed size in every lift record.

## Translated orbits

A pattern `[a,b,[x1,y1],...]` starts with constant vectors `a,b` of length
`m`. Place the marks at distinct positions, adding each pair of increments
to the corresponding coordinates mod 6. Include all distinct placements.
A list of length s with multiplicities n_j has size
`(m)_s / product(n_j!)`, where the numerator is a falling factorial.

The [C++ search](../experiments/muse_mv/orbits.cpp) enumerates backgrounds
and nonzero increments, rejects zero-sum sublists of diagonal products
(move those marks to fresh positions) and marks that allow a swap preserving
one vector. It checks both directions of every overlap, builds the
compatibility graph and solves the weighted clique problem by branch and
bound. The unrestricted run requires a translated five-mark family with
all increments (1,1) and searches additional patterns of support at most four.
The restricted runs search support at most three with no forced seed.
For each ordered pair of patterns the verifier fixes the left placement,
places r labeled right marks injectively on its support and evaluates a
representative dot product. The other t−r marks have `(m-s)_(t-r)`
placements. It divides out identical marks and checks the total is exactly
the product of orbit sizes, with precisely the identical placements yielding zero.

| m | [captured M](../experiments/muse_mv/captures.jsonl) | PR #69 classic | elementary shell |
|---:|---:|---:|---:|
|16|6,188|15|3,213|
|17|8,228|16|4,608|
|20|19,114|19|11,970|
|24|45,357|23|34,155|
|32|216,752|35|170,841|
|48|1,732,985|84|1,536,101|
|56|3,904,516|120|3,481,731|
|64|8,259,888|120|7,032,753|
|96|61,280,625|286|57,949,449|
|128|265,598,656|455|254,247,777|

For example at 48 the size is
`C(48,5)+C(48,3)+48·47+C(48,2)+1`. At 128 it is
`C(128,5)+3C(128,3)+C(128,2)`. Each capture also beats `C(m,5)`.
The elementary comparison uses `C(m−1,5)+(m−1)(m−2)`. The finite classic
column uses the PR #69 canonical support convention, charging the union of
monomials including a nonzero constant. The verifier inverts the binomial
basis for both prime powers strictly above √w. Larger powers beyond w
give the same test. For h>w any positive degree costs at least h positions,
so h≤128 suffices. This finite comparison is distinct from an asymptotic bound.

## Closed and mixed products

For Gram G write J for all ones and H for the entrywise square modulo 3.
All output dimensions are the maximum of the two **Gram** ranks.
The gadget `Q(x,y)=x+y−xy` preserves both sets in the table, including
the two axes. On the four-element set, an odd input forces odd output.
If neither is odd the only nonzero possibility is 4, which is idempotent.

| m | [S = 134](../experiments/muse_mv/s134.jsonl) | [S = 1345](../experiments/muse_mv/s1345.jsonl) | ranks of the square lift for 134 | ranks of the square lift for 1345 |
|---:|---:|---:|---:|---:|
|6|49|49|48, 48|48, 48|
|7|56|56|63, 63|63, 63|
|8|72|84|80, 63|80, 63|
|9|90|102|99, 99|99, 99|
|10|110|165|120, 120|120, 120|
|11|122|187|143, 143|120, 143|
|12|169|299|168, 168|168, 168|

The 35-point input has ranks 4 and 6. Its square has ranks 24 and 48
and size 1,225. With the new 49-point input the square has size 2,401.
The 299-point square gives 89,401 at 168. In all fourteen searched rows
the k-fold dimension is `(m+1)^k−1`, so `log M_k/log m_k` decreases to
`log M/log(m+1)`. In particular it goes from 2.172066 to 2.010653 to
2.000107 at k = 1, 2, 4 for the 49-point seed.

For each prime the exact kernel is `J−⊗(J−G_i)`. Put K_i = J−G_i.
Multiply the K ranks. Add one if the all-ones vector is in neither space
of the tensor product. If it is in both, subtract one precisely when the
product of `1ᵀ K_i⁻ 1` is 1, using any solution of `K_i z = 1`.
Otherwise leave the rank unchanged. This follows by eliminating a rank-one
update. Membership in the row or column space holds iff it holds in every factor.

The mixed filter uses binary OR and ternary `x²+y²`. Its ternary matrix is
`H₁⊗J + J⊗H₂`. Restrict to tuples with at most one non-anchor coordinate,
whose rows and columns span the matrix by additivity. Subtract the anchor
row and column. The interior is block diagonal with blocks
`D=H−H[:,0]−H[0,:]`, and a single shared row and column remain.
The verifier eliminates these borders exactly. For all products, residue
multiplicities multiply independently. Pushing them through each gate and
checking the zero count and total covers the entire ordered Cartesian square.

| Inputs | binary rank | ternary rank | M |
|---|---:|---:|---:|
|87 × 196|48|48|17,052|
|196 × 147 from the supplied 192|48|48|28,812|
|196 × (7 × 22)|48|48|30,184|
|(7 × 25)²|48|48|30,625|
|49 unit labels × 1,128 pairs, split CRT|48|48|55,272|
|196²|48|54|38,416|
|196 × 238|62|63|46,648|
|196 × 378|69|72|74,088|
|196 × 570|76|81|111,720|
|196 × 825|83|93|161,700|
|196 × 1,155|90|105|226,380|
|196 × 1,573|97|117|308,308|
|238 × 1,573|125|126|374,374|

`trim22` retains the 22 most populous equal-row classes of H in the
192-point input. The grid inputs take the seven binary labels in the last
ternary-zero fiber of the 49-point seed and use independent ternary labels
with test J−I. The separate split construction uses the seven indices
`73,93,96,125,174,187,195` (zero-based) in the supplied 196-point list.
All off-diagonal dots there are 1. Apply PR #75's OR to two copies,
giving J−I on 49 labels. For the second
factor, take indicators of all pairs in 48 positions against their
complements, whose distinct dots are 1 or 2. Use `3x+4y` to combine them.
This uses a different allowed domain on each axis.

On iterating the mixed filter in a balanced binary tree, the square of
the ternary output is OR of the child squares. Thus at the last step the
two summands are OR products on k/2 factors. For the 196-point seed the
ranks are exactly `7^k−1` and `2(28^(k/2)−1)`. To see the second formula,
the complement of each summand has rank `28^(k/2)`, contains both ones
vectors and has inverse pairing 1. Subtracting the anchor leaves rank one
less with both borders in the span and zero Schur complement. For PR #69's
238-point seed neither ones vector is in the complement spaces. Here the
centered block retains full rank, the border pairing is −1 and the sum
has rank `2·35^(k/2)+1`.

| k | binary rank, 196-point seed | ternary rank | M | log M / log m |
|---:|---:|---:|---:|---:|
|2|48|54|38,416|2.646345|
|4|2,400|1,566|1,475,789,056|2.712560|
|8|5,764,800|1,229,310|2,177,953,337,809,371,136|2.712414|

The local increase ends when the binary cost dominates. The limiting
exponent is log(196)/log(7). These iterations all have normalized c tending
to zero. The [lift records](../experiments/muse_mv/lifts.jsonl) give section,
index, inputs or parameters, then the two ranks and M. The BBR parameters
are A, B, variant (0 short, 1 long), k, alphabet size, and the two degrees.

## Optimality of the full-base filters within the tested budget

This argument concerns polynomials in the input residues on Cartesian
products of the eight supplied and six PR #69 lists, before restricting
any indices. Every one realizes all six residues. Setting the other prime
component to zero forces binary OR and forces a ternary function nonzero
everywhere except the origin. Thus no sublinear binary degree works.
Four or more factors already cost at least `5^4−1` by the complement ranks.

Reduce each ternary exponent to 0, 1 or 2. On a single factor restrict
both arguments to the zero-sum subspaces, eliminating J. Let r be the
remaining rank of G. Further restrict to the left and right kernels of
this centered G and let s be the surviving rank of H. The verifier computes
these restrictions by pivot elimination. A maximal monomial in the
coordinatewise order gives a rank lower bound by multiplying r for its
linear coordinates and s for its squared coordinates, on its support.
Use anchor indices elsewhere. Lower exponents vanish on at least one
restriction. In particular for two factors any degree above two costs at
least the minimum of `s₁s₂, s₁r₂, r₁s₂`. There are six admissible quadratics
by enumeration. Those without a cross term are scalar multiples of
`x²+y²`. With a cross term, the doubly centered block and the two
single-coordinate restrictions killing G form a block diagonal restriction
of rank `r₁r₂+s₁+s₂`. All four bounds meet or exceed the attained
ternary rank on every input pair. The verifier checks those inequalities.

For triples still fitting the binary budget, r≥5 and s≥13 on each factor.
A term involving all three variables and a square costs at least 325.
A term with two squares on a pair costs at least 169. If xyz occurs, its
block costs 125. Any term with a square adds a disjoint block costing
at least 13 by killing G there and anchoring unused coordinates. Without
any square, setting one variable to zero leaves a linear-on-each-axis
two-variable form, impossible by the quadratic enumeration. If xyz is
absent, two different pairs with a squared cross term cost at least
`2·13·5=130` since a cross block would require all three variables.
Otherwise relabel so only x,y can have squared cross terms. As a polynomial
in z the form is `az²+L(x,y)z+P(x,y)`, with L affine and P of degree at
most three. For a=0, L must vanish away from the origin yet be nonzero
there, impossible. For a nonzero, complete the square. The remaining
function must vanish at the origin and equal a at every other point, as
the only nonzero square in F3 is 1. This needs degree four by the unique
reduced polynomial `a(x²+y²−x²y²)`. Thus no such triple fits 128.

## A weak-OR improvement for unrestricted residues

Use the seven-point subfamily above. Group s letters via PR #75 to get an
exact mismatch bit on q = 7^s symbols. Both primes now see the same support.
The outer polynomial uses k such bits, of weight w. In contrast, on the
unrestricted input one can realize A pure binary mismatches (residue 3)
and no ternary mismatch, so separate divisibility tests can fail even if
the case of empty binary support is protected.

Let A = 2^a, B = 3^b, a≥1, b≥0. Use
`F₂(w) = [A does not divide w]`. Put
`t = (w A⁻¹ mod 3B) = Bh + l` with 0≤l<B and 0≤h≤2. Write E = [l≠0].
Use either row of the table.

| variant | k | F₃ | degrees over F₂, F₃ |
|---|---|---|---|
| short | A(2B+1)−1 | E+h | A−1, B |
| long | 3AB−1 | E+(1−E)h | A−1, 2B−1 |

If F₂ vanishes, t=w/A. On positive multiples the short case has
1≤t≤2B, so h=2 implies l=0, and the long case has 1≤t<3B.
Both yield a nonzero ternary value. At zero both values vanish.
The short test can output 2 modulo 3. The construction does not promise
the canonical three residues.

Here are details of the degree calculation. The weight basis is
`C(w,j)`, realized by the j-th elementary symmetric polynomial. By Lucas,
the low-digit zero test `1−E` has degree B−1, with top coefficient 1
by binomial inversion. The high digit is `C(t,B)`. Multiplication by
this digit sends `C(t,j)` to `C(t,B+j)` for j<B. Scaling the argument by a
unit u representing A⁻¹ preserves the degree. Indeed in
`(1+X)^(uw) = (1+((1+X)^u−1))^w`, the transformation on the binomial
basis through order j is triangular with diagonal u^j. All indices here
are less than 3B so reduction of t is harmless. The binary calculation
is the corresponding low-digit test. The outer degree is O(√k) in the
balanced regime. Counting individual source symbols instead of q-ary
blocks can cost an additional factor s.

To include the full 196-point witness with residue x, use the final gate
`x+(1−x)F₂` modulo 2 and `x²+(1−x²)F₃` modulo 3. A nonzero x forces
one output to 1, and for x=0 the outer test is unchanged. Thus
`M = 196 q^k`. For a prime p write c_j for the coefficient of
`C(w,j)` in F_p, computed by forward differences. The exact ranks are

```
R_p = sum_{j with c_j nonzero} C(k,j)(q−1)^j
r₂ = 6 + 7 R₂
r₃ = 27 + 28 R₃.
```

Indeed q≡1 mod 6, so a letter space splits into constants and the
sum-zero subspace. J and J−I act there by (1,0) and (0,−1), respectively.
On a tensor with j sum-zero positions the eigenvalue is (−1)^j c_j.
The all-constant space retains the base test, and each active nonconstant
space carries its complement. The verifier checks those four small ranks.
For example A=4, B=3, k=27, q=7 gives ranks 4,512,192 and 18,044,235 with
M=196·7^27. The ten finite tests check every weight and all six residues
with ordered-pair multiplicities, including two cases with over 1,700 blocks.

### Normalization and comparison

Write d for the larger outer degree. If `k/d² → ρ>0` and
`log q / log d → u>0`, then

```
log m = (1+u+o(1)) d log d
log M = (ρu+o(1)) d² log d
c = log M · log log m / (log m)² → ρu/(1+u)².
```

The top nonzero rank term supplies the lower estimate and the sum up to
d supplies the upper estimate by Stirling. Choose u=1. Along powers
A/B→1 with A,B growing, the short row has ρ→2. Such powers exist by
irrationality of log 2 / log 3 and rational approximation. Taking q a
power of seven within a factor seven of d gives **c→1/2**. Fixing the
alphabet instead would give c→0.

[Grolmusz (2000), Theorem 1.2, Remark 1.1 and Lemma 3.2](https://www.cs.umd.edu/~gasarch/TOPICS/const_ramsey/Grol2000.pdf)
states existence of a positive constant and gives a rough estimate.
It does not state a sharp numerical record. For its explicit k-letter,
k-position construction, the cost bound is `10 k^(2d)/d!` for modulus
six. With balanced canonical powers approaching √k this corresponds to
ρ=1 and u=2, hence **2/9**. Rounding can reduce that value.
Even optimizing q in the canonical two-period construction gives at most
**1/4** at leading order, because k is smaller than the product of the
periods and each period is at most d+1. This compares explicit
parameterizations. It is neither an upper bound on matching-vector
families nor an improvement to the growth order. The gain survives removal
of the fixed 196-point gate.

### Covering every large dimension budget

Let the budget be m and T = log m / log log m. Set x=A/T. Write z=B/T
in the short row, z=2B/T in the long row, and v=2 or 3/2 respectively.
Then `k=(v x z + o(1))T²`, `d=max(x,z)T+O(1)`. Put β=max(x,z).
Choose q the largest power of seven at most `T^(1/β−1)`. In the ranges
below β stays bounded away from zero and one. Thus the log cost is at most
`T log T + O(T) < log m` eventually, and the normalized size relative to
the budget is

```
v min(x,z)(1−max(x,z)) + o(1).
```

For target 3/10, put α=(3/10)/v. It suffices that x lie in
`I(z,α)=[α/(1−z), 1−α/z]`. Choose B so y=B/T is in [1/5,3/5].
For y in [1/4,3/5], I(y,3/20) spans a factor of at least two
by `(y−1/4)(y−3/5)≤0`. For y in [1/5,1/4], use either the long row at B
or the short row at 3B. The intervals I(2y,1/5) and I(3y,3/20) overlap
and together span a factor of at least two. The two needed inequalities are

```
1−1/(10y) ≥ (3/20)/(1−3y)
1−1/(20y) ≥ (2/5)/(1−2y).
```

After clearing positive denominators both follow from concavity and the
two endpoints. Hence some power of two divided by T always fits. This
proves **c ≥ 3/10 − o(1)** for every sufficiently large dimension by padding.
The argument supplies a uniform lower bound, without identifying a best
uniform constant.

## Reproduction

Use Python 3.10+ with NumPy, a C++17 compiler and GNU timeout. Run from
the repository root. Each command has its own sub-three-minute limit.
Replace `python3` with a NumPy-enabled interpreter if needed.

```sh
D=experiments/muse_mv
T=$(mktemp -d)
timeout -k 1s 175s c++ -std=c++17 -O3 -Wall -Wextra "$D/orbits.cpp" -o "$T/orbits"
timeout -k 1s 175s "$T/orbits" | diff - "$D/captures.jsonl"
timeout -k 1s 175s "$T/orbits" 134 | diff - "$D/s134.jsonl"
timeout -k 1s 175s "$T/orbits" 1345 | diff - "$D/s1345.jsonl"
timeout -k 1s 175s python3 scripts/verify_muse_mv.py
timeout -k 1s 175s python3 scripts/verify_muse_mv.py --emit "$T/lifts.jsonl"
diff "$D/lifts.jsonl" "$T/lifts.jsonl"
timeout -k 1s 175s python3 scripts/verify_muse_mv.py --direct 16 17 18 19 20 21 22 23 24
timeout -k 1s 175s python3 scripts/verify_muse_mv.py --direct pr75,pr75,or s134_6,s134_6,or sym_m7,nonsym_m6,square sym_m7,trim22,square
timeout -k 1s 175s python3 scripts/verify_muse_mv.py --direct sym_m7,grid22,square grid25,grid25,square split
timeout -k 1s 175s python3 scripts/verify_muse_mv.py --direct sym_m7,sym_m7,square sym_m7,pr9,square
```

To compare the reconstruction with an existing local copy of PR #69,
pass `--pr69 /path/to/wave15b_witnesses.json` to the default check.
Each direct case can also be run separately. The checker never requires
both pull requests to be merged.
