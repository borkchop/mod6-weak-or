# Origin separators, glued zero flats and cubic derivatives

For a binary polynomial $q$ with $q(0)=0$, let $o(Z(q))$ be the minimum
degree of a ternary multilinear polynomial equal to $1$ at the origin
and $0$ on all other zeros of $q$. All ranks below are binary polar ranks.

| Result | Scope | Verification |
|---|---|---|
| $o(Z(q))>k$ iff there is a pointed ternary certificate through degree $k$ | Every $q$ | Lean |
| $o(Z(q))≥⌊N/4⌋$ | Cubic, $N≥26$, all positive shifts of rank at most four | Lean |
| $o(Z(q))=2t+s$, largest linear zero flat has dimension $⌊3t/2⌋+s$ | XOR of $t$ specified triples, $s$ free bits | Proof below, small cases checked in Python |
| A certificate on $L$ flats of dimension at most $r$ requires $2^{k+1}≤L2^r$ | Arbitrary weights and overlaps | Lean |
| No fixed polynomial number of genuine zero flats suffices for a universal $ω(\log N)$ bound | Worst case over binary polynomials | Counting proof below |

The unrestricted cubic case at $N=28$ and the general superlogarithmic
lower bound remain open. The Lean cubic theorem assumes the
rank condition in the table. High rank by itself does not produce a pair.

## The exact criterion

In [OriginSeparator.lean](Mod6WeakOR/OriginSeparator.lean),
`OriginSeparator.of_weakOR` uses the existing squarefree product
`separatorOf`. For binary degree $a$ and ternary degree $b$ it gives
$P=1-F^2$ on the whole Boolean cube, with degree at most $2b$. At zero
$F=0$. At any other binary root, weak OR forces $F$ to be a nonzero
element of $\mathbb F_3$, hence $F^2=1$.

A certificate through degree $k$ is a function $μ$ on the cube with
$μ(0)≠0$, support in $Z(q)$ and

$$
\sum_{x:T\subseteq\operatorname{supp} x}μ(x)=0
\qquad (|T|≤k).
$$

The empty monomial is included. Pairing with $P$ gives both $0$ and
$μ(0)$. Conversely, if the masked evaluation map of degree-$k$
polynomials misses the origin delta, a linear functional separating the
delta from the image gives these weights. This proves
`OriginSeparator.no_separator_iff` and
[`CoupledEquiv.lt_originDegree_iff_certificate`](Mod6WeakOR/CoupledEquiv.lean).
Existence of a degree-$2b$ separator alone need not supply a degree-$b$
partner.

Over $\mathbb F_2$ use $1-q$ on $Z(F)$. Equivalently take an odd set
of **nonzero** zeros of $F$ on which every nonconstant monomial through
degree $a$ has even incidence. Adding the origin kills the constant
moment. See `no_binary_partner_of_odd` and the related binary
[affine-flat symmetric differences](Mod6WeakOR/GluedFlatObstruction.lean).

## Cubics at 28 variables

[PolarPlane.lean](Mod6WeakOR/PolarPlane.lean) improves the
[previous rank-four bound](PolarRankTwoComplete.md) at multiples of four
from 28 onward. Let $f$ be a separator of degree $k<⌊N/4⌋$.
A nonzero vector $a$ is active when $f(a)≠0$, so $q(a)=1$. Write

$$
Q_a(x)=q(x+a)+q(x)+q(a),\qquad
B_a(x,y)=Q_a(x+y)+Q_a(x)+Q_a(y).
$$

Each $Q_a$ is quadratic. Its polar rank is the rank of $B_a$.
By [active_costly](Mod6WeakOR/CubicGate.lean), for an active shift
there is no ternary polynomial of degree at most $N-2⌊N/4⌋$
nonzero at zero and supported on $Z(Q_a)$. Otherwise multiply it by
$f(x)f(x+a)$ to get a nonzero polynomial of degree at most $N-2$
supported on just $\{0,a\}$.

The [active flat lemma](Mod6WeakOR/FlatWeight.lean) gives a
three-dimensional subspace $V$ on which $f$ is nowhere zero, since
$4k+3≤N$. The following argument applies to **each** such $V$.
It takes place in the support of $f$. The zero flats in the next section
are different objects.

1. Suppose all seven nonzero directions $a$ in $V$ have rank at most
   four. Call $i$ a miss at $a$ if $Q_a(e_i)=0$. Two distinct misses
   must have $B_a(e_i,e_j)=1$. Otherwise pin both units in an isotropic
   subspace of codimension at most two. To pin $v$, replace $W$ by
   $(W∩\ker B_a(v,-))+⟨v⟩$ when $v$ is outside $W$. The second step
   retains the first unit by orthogonality. The kernel of the linear
   restriction of $Q_a$ costs at most one more equation. Its three
   defining forms, padded by zeros, have two common zero columns.
   The [three-parity gate](Mod6WeakOR/FanoFour.lean) contradicts
   the preceding degree constraint.
2. Thus at most five coordinates miss at any $a$. Six would give the
   invertible six-by-six pairing matrix $I+J$ in characteristic two,
   where $J$ is all ones.
3. Each $i$ misses an odd number $m_i$ of the seven directions.
   Indeed $v↦Q_v(e_i)$ is quadratic, zero at zero, and sums to zero
   on the three-bit cube. If $m_i=1$ and $a$ is its miss, the function
   on $V$ is invariant under addition of $a$. Polarization gives
   $B_a(e_i,V)=0$. On $V$, $Q_a$ is zero exactly at $0,a$, so there
   are two vectors in $V$ with pairing one. Four singleton misses at
   $a$ would give a nonsingular four-by-four block orthogonal to this
   nonsingular pair. This would require rank at least six.
4. Counting misses plus two extra for each singleton gives

$$
3N≤\sum_i (m_i+2[ m_i=1 ])≤7(5+2·3)=77.
$$

For $N≥26$ this is impossible. Thus `high_direction` puts a rank-six
or higher derivative on **every** such active three-flat. If all
positive shifts have rank at most four, `rank_four_origin` gives
$o(Z(q))≥⌊N/4⌋$ and `rank_four_weakOR` gives $N≤8b+3$.
At $N=28$, `certificate28` supplies a dual through degree six.
No assumption on the linear or quadratic coefficients is needed.

## A strict improvement from overlapping zero flats

Let $g(x,y,z)=xy+xz+yz+xyz$ over $\mathbb F_2$. It is one exactly
at weight two. Its zero set $A$ is the union of the four binary lines
through the origin in the four odd directions. Give $0$ and each unit
weight $1$ in $\mathbb F_3$ and give $111$ weight $2$. The total is
$6$ and each coordinate sum is $3$. Thus all four moments vanish.
No two-dimensional linear flat lies in $A$, because the sum of any
two distinct odd directions has weight two.

Take $q=\bigoplus_{i=1}^t g(x_i)$ on $t$ disjoint triples with $s$
additional free bits. The product of the weights above and the factors
$(1,-1)$ on the free bits is supported on
$A^t×\{0,1\}^s⊆Z(q)$. This is a union of $4^t$ linear flats of
dimension $t+s$. Every monomial of degree less than $2t+s$ misses the
local threshold in some factor, so its moment is zero.

### Matching upper bound on the entire zero set

In ternary Boolean functions put $σ=(-1)^g=1+xy+xz+yz$ and
$D=(1-x)(1-y)(1-z)$. Decompose

$$
L=-x,\quad H=σL,\quad M=D-L-H.
$$

Their degrees are at most $1,3,2$, respectively, since the cubic
coefficients of $D$ and $H$ agree. Multiplication by $σ$ exchanges
$L,H$ and fixes $M$. Expand the product of the $t$ copies of
$D=L+M+H$. For each term choose either that term or its product with
$\prod_i σ_i$, whichever has the smaller degree bound. The two bounds
sum to $4t$. On $Z(q)$ both terms have the same values, even when
several weight-two triples cancel. Multiplying by the origin delta on
the free bits gives **$o(Z(q))=2t+s$**.

### Maximum dimension of a single zero subspace

Here is a bound on the **full** $Z(q)$, including the extra zeros from
XOR cancellation. Ignore the $s$ free bits initially. Let $W$ be a
linear zero flat and let $m$ triples have full projection from $W$.
The three coordinate forms of each such triple span a three-space
$U_i⊆W^*$. Their exterior products $τ_i$ satisfy $\sum_i τ_i=0$.
Indeed, after Boolean reduction the coefficient of each degree-three
monomial in the restriction is the sum of the corresponding three-row
minors. The determinant has no signs in characteristic two. Deficient
projections contribute zero.

Put $p=\dim\sum_i U_i$. We show $2p≤3m$. For $m=0$ this is immediate.
Otherwise extend scalars to an infinite field of characteristic two,
which preserves dimensions. Choose a functional on $\sum_i U_i$ nonzero
on each $U_i$. Contract the $τ_i$ by it to get nonzero decomposable
bivectors $β_i$ with support planes $H_i$ and $\sum_i β_i=0$.
Write $H=\sum_i H_i$ and $h=\dim H$.

* Write $β_i=u_i∧v_i$. The matrix with successive columns $u_i,v_i$
  has rank $h$. Its rows are totally isotropic for the standard
  symplectic form on $2m$ coordinates, precisely because $\sum_i β_i=0$.
  Hence $h≤m$.
* Choose $y_i∈U_i$ with functional value one, so $τ_i=y_i∧β_i$.
  In a basis extending one of $H$, the component of $\sum_i τ_i=0$
  with exactly one factor outside $H$ gives
  $\sum_i [y_i]⊗β_i=0$ in $((\sum_i U_i)/H)⊗\bigwedge^2 H$.
  The classes $[y_i]$ span the quotient, so this gives $p-h$
  independent relations on the $β_i$. If their span has dimension
  $b$, then $b≤m-(p-h)$. Choosing $b$ of the bivectors as a basis
  shows $h≤2b$, since all contractions of their linear combinations
  lie in the span of the chosen planes.

Combining these inequalities gives $2p≤2m+h≤3m$.
The kernel of projection onto the full triples has dimension
$\dim W-p$. On any two-dimensional projection the restricted $g$
is quadratic with nondegenerate polar form. Indeed there are either
one or three nonzero even vectors in the plane, so its top coefficient
is one. On a line the polar form is zero. The kernel is totally
isotropic in the direct sum of these remaining spaces, contributing
at most one dimension per remaining triple. Thus
$\dim W≤p+t-m≤⌊3t/2⌋$. Equality follows by tying triples in identical
pairs and using one zero line on a leftover triple. Free bits add $s$
to the maximum.

On any single linear zero flat of dimension $r$, choose $r$ independent
ambient coordinates on it. The product of their complements separates
zero there in degree at most $r$. An affine flat missing zero cannot
support a pointed certificate alone. Consequently the difference
$2t-⌊3t/2⌋$ is a genuine gain over **any** single flat. For $t=9,s=1$
on 28 bits the two values are **19 and 14**.

The gap also occurs at growing degree. For $d≥4$ append $d$ new bits
and XOR their degree-$d$ product into the cubic with $s=0$. A zero
flat cannot project surjectively onto these bits, since the resulting
top degree $d$ could not cancel. Its maximum dimension is exactly
$⌊3t/2⌋+d-1$, achieved by setting one new bit to zero. The same
restriction gives origin degree at least $2t+d-1$. For the reverse
bound extend the decomposition above to this block, using sign
$σ'=1+\prod_j z_j$, $L'=(-1)^d$, $H'=σ'L'$ and
$M'=\prod_j(1-z_j)-L'-H'$. Again the sign swaps the outer two terms
and fixes the middle, now of degree at most $d-1$. The two degree
bounds on this block sum to at most $2(d-1)$. This proves equality,
in particular for $d$ growing like $\log t$. These are structured
families, so the example does not prove a universal bound.

### A second 28-bit check

Take $t=1,s=5$. The four six-flats meet in a five-flat, with
$4·64-3·32=160$ points. Their dual through degree six survives every
extension of this eight-bit restriction to 28 variables by setting
the last 20 bits to zero. There are $2^{3590}$ zero-constant cubic
extensions because $\sum_{j=1}^3(\binom{28}j-\binom8j)=3590$.
For one explicit extension, number bits from 0 and add to $g(x_0,x_1,x_2)$

$$
x_0\left(\sum_{j=0}^4 x_{3+j}x_{8+j}+
\sum_{j=0}^6 x_{13+2j}x_{14+2j}+x_8x_{27}\right).
$$

All bits occur and $a=e_0+e_1$ is positive with derivative rank 26.
The certificate checks all 499,178 monomials through degree six with
zero violations. This specific extension may have larger zero flats
elsewhere. The six-dimensional maximum refers to the eight-bit face.

### Exhaustive eight-bit cross-check

Among all $2^{92}$ labeled binary polynomials of degree at most three
with zero constant on eight bits, **4,957,344** have a pointed ternary
dual through degree six but no single zero flat supporting one.
Of these, **995,022** have no linear zero hyperplane at all.

The 247 degree-at-most-six monomials are linearly independent on the
cube by subset inversion. Their annihilator has dimension nine. Every
function $(-1)^{|x|}h(x)$ for affine ternary $h$ is in it by the
alternating sum on a missing coordinate, so these give the entire
annihilator. Normalize $h(0)=1$. Up to permutations there are 45
types given by the counts of positive and negative coefficients.
For a fixed $h$, solve the binary linear constraints $q(x)=0$ wherever
$h(x)≠0$. This leaves a linear space of candidate cubics.

A single flat must contain zero and have dimension at least seven
by the support bound. On a hyperplane with equation $a·x=0$ over
the binary field, characters indexed by $u$ and $u+a$ agree.
When $a$ has weight at least three, the lighter of these indices has
weight at most six. Since the character indexed by $u$ is a product
of $|u|$ linear factors, the character average giving the origin delta
then has a representative in degree six. Normals of weight one or two
give a free seven-bit cube with one coordinate zero or two equal,
which does support a certificate. These 36 hyperplanes are exactly the
single-flat exclusions, including the case of the full zero cube.

[The census](experiments/glued_eight.py) skips two types supported
on these hyperplanes from the outset. It enumerates the remaining
binary kernels, removes all single-flat cases and checks that the
vectors where $q=1$ span the full ternary eight-space for every
survivor. Consequently the equations $h(x)=0$ on those vectors
determine the eight coefficients uniquely. Multiplying by the number
of placements of each coefficient type counts labeled cubics once.

## What scaling permits

In [GluedCover.lean](Mod6WeakOR/GluedCover.lean),
`Annihilates.support_card_lower` proves that a nonzero measure over
any commutative ring annihilating degrees through $k$ has support
size at least $2^{k+1}$. Split on a coordinate that varies on the
support. The two nonzero slices annihilate degrees through $k-1$ by
multiplication by $x_i$ or $1-x_i$. Induct, starting with the bound
one for a nonzero measure without moment conditions. Consequently
`Certificate.cover_bound` gives

$$
2^{k+1}≤L2^r, \qquad k+1≤r+\log_2 L
$$

for any cover by $L$ sets of size at most $2^r$. If all pieces contain
zero the right side of the first inequality improves to
$1+L(2^r-1)$. This allows arbitrary weights, including cancellations.

For a worst-case host, choose a uniform binary degree-at-most-$d$
polynomial with zero constant. Put $B(r,d)=\sum_{j=0}^d\binom rj$.
On a fixed affine $r$-flat the restriction map before fixing the
constant is onto. Indeed each intrinsic affine coordinate extends
to the ambient space and substitution preserves the degree bound.
Fixing the constant costs at most one dimension. The probability
of identically zero restriction is at most $2^{1-B(r,d)}$.
There are at most $2^{(r+1)N}$ choices of base point and ordered
directions. Whenever

$$
B(r,d)>(r+1)N+1
$$

some $q$ has **no** affine zero flat of dimension $r$ or larger.
A certificate on genuine zero flats killing through $2d$ for that
host therefore needs $L≥2^{2d+2-r}$. This is a necessary condition
on any such certificate, independent of whether one exists.

| $N$ | $d$ | First $r$ passing the test | Required $L$ |
|---:|---:|---:|---:|
| 256 | 16 | 12 | $2^{22}$ |
| 4,096 | 24 | 17 | $2^{33}$ |
| 65,536 | 32 | 21 | $2^{45}$ |
| 1,048,576 | 40 | 25 | $2^{57}$ |

For $d=⌈C\log_2 N⌉$ with fixed $C>1$ and sufficiently large $N$,
take $r=⌈\log_2 N⌉+⌈\log_2\log_2 N⌉+2$. Then $r≤d$ and
$B(r,d)=2^r≥4N\log_2 N>(r+1)N+1$. Thus
$L=Ω(N^{2C-1}/\log N)$. For each proposed fixed exponent $A$,
taking $C>\max(1,(A+1)/2)$ defeats an $N^A$-flat limit. This still
allows the exponent to depend on $C$, or an implicitly described large
family. At $N=28,d=3$ the first such $r$ is 14, so this estimate
alone gives no useful numerical obstruction at 28.

There is a related limit even when pieces can leave the zero set.
Suppose one sums $L$ scalar-weighted indicators of arbitrary affine
flats and requires only the **surviving support** to lie in $Z(q)$.
Each piece takes at most $N^2+N+2$ bits to describe by a generating
list padded with zero directions, a base point and a ternary weight.
If $L(N^2+N+2)<4^d-1$, the
[existing menu theorem](EmbeddingBarrier.md) at $k=2d+1$ gives one
$q$ avoiding all such supports of origin degree above $2d$, since
$\sum_{j=1}^d\binom{2d+1}j=4^d-1$. This second argument requires
a bounded description of the weights. The first argument works for
completely free weights on genuine zero flats.

## Reproduction

Run from the repository root.

```sh
lake build
python3 experiments/glued_origin.py
python3 experiments/glued_eight.py
```

[The checker](experiments/glued_origin.py) enumerates all linear zero
subspaces on one, two and three triples by reduced echelon bases.
The counts by increasing dimension, starting at zero, are
`[1, 4]`, `[1, 33, 94, 24]` and `[1, 259, 5425, 6868, 288]`.
It checks the primal degrees by ternary Möbius inversion, all zero-set
values on these small instances and on the eight-bit case, and the
dual moments by direct summation. At 28 bits it tests the sparse lift
directly and checks the stated derivative ranks. The nine-triple values
use the product proof above. No enumeration of the full 28-bit cube
or of all cubic polynomials is used.
