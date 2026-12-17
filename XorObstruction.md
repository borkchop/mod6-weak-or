# What forces the doubling in XOR descent?

**Open.** I found no universal $O(c^d)$ arity bound with $c<2$. There are
three distinct obstructions. Their hypotheses matter.

| Status | What the result covers | What it forces |
|---|---|---|
| Proved in Lean | One rule in the mixed differences working across all degree-$d$ weak pairs | A monomial of symbolic weight at least $d2^d$ |
| Proved below | The ordinary square-complement product, with no binary promise | Exact degree $d2^d$ on a specified cube. Random $F$ resists **all** pivot choices through depth $d-2$ |
| Proved below | Valid pairs with $r=d$ and $N=\Theta(d^2)$ | Every pivot sequence through $\lfloor\log_2 d\rfloor-9$ loses exactly one binary degree per step and has near-full ternary doubling, even for a local rule chosen separately for each batch |

The last two proofs are mathematical arguments outside Lean. None of the
three gives a valid pair of exponential arity. In particular they do not
exclude a better arity bound.

## Proved — notation and the local model

Write $P=1-F^2$ on the Boolean cube, interpreted in $\mathbb F_3$.
A batch of $t\ge1$ independent XOR pivots spans a binary subspace $W$ of
size $m=2^t$. Deleting one moved bit at a time gives a coordinate set $E$
of size $t$ on which $W$ projects bijectively. The remaining face is
$X=\{x:x_E=0\}$. A batch is legal if $F|_W=0$. By induction the ordinary
descent has

$$
q_W(x)=1+\sum_{w\in W}q(x+w)\quad\text{over }\mathbb F_2,\qquad
H_W(x)=\prod_{w\in W}(1-F(x+w)^2)\quad\text{over }\mathbb F_3.
$$

Weak-OR validity implies that $q_W(0)=0$, $H_W(0)=1$, and $H_W$ vanishes on
every other zero of $q_W$ in $X$. At the origin only the endpoint $0$ is
a binary zero. Away from the origin, an odd number of endpoints must be
binary zeros for $q_W(x)=0$, and none of the endpoints is the origin.

A **local rule** is any function of $(F(x+w))_{w\in W}$ with no other
dependence on $x$. If every nonzero profile occurs on a forbidden row
$x\ne0,\ q_W(x)=0$, normalization forces the rule to be the delta at the
zero profile. This conclusion permits the choice of a different rule for
each pair and batch when the profiles are complete on that batch.

## Proved in Lean — the exact uniform obstruction

See [XorObstruction.lean](Mod6WeakOR/XorObstruction.lean), namespace
`Mod6Statements.XorCost`.

* `forced_delta` and `Complete.recode` handle the profile condition and
  invertible recodings fixing zero.
* `no_omitted_slots` excludes any additive sum whose individual terms
  each omit some input, even when each term omits a different input.
  Summing over that coordinate gives zero in characteristic three.
* `all_slots` proves that every polynomial representing a nonzero delta on
  $\mathbb F_3^m$ has a monomial with exponent at least two in **every**
  slot. Sum the polynomial over all profiles. A monomial with an exponent
  zero or one contributes zero. The delta has nonzero sum.
* `batch_lower` gives the weighted version. With free entries of costs
  $d-|S|$ indexed by $S\subseteq[t]$, $t\le d$, the lower budget is
  $2\sum_S(d-|S|)=2^t(2d-t)$, by pairing complementary subsets.

These weights apply when pivot blocks are disjoint and frozen outside
the free face. In the expansion $F(y,x)=\sum_S y^S G_S(x)$ in address
bits, $\deg G_S\le d-|S|$. The $G_S$ are the mixed differences,
an invertible linear recoding of the row of evaluations. The same weights
need not hold for unrestricted XOR shifts overlapping free coordinates.

At $t=d$ the top difference is constant and zero on a legal cube.
`live_budget` and `full_batch` **delete** that slot. Its cost was zero.
All other profiles really occur across valid pairs, as shown by
`probe_address`, `twoZeros_eval` and `realize`. Given any nonzero vector
$(u_S)_{S\subsetneq[d]}$, use $d$ address bits $y$ and one extra bit $b$.
Set

$$
F(y,b)=b\sum_{S\subsetneq[d]}u_S y^S .
$$

The first row is a ternary zero cube. On the second row choose an address
$v$ with $F(v,1)\ne0$ by taking a minimal nonzero coefficient. Make $q$
zero exactly at $(0,0)$ and $(v,1)$. Its binary degree is at most $d$
because the full coefficient of a function on $d+1$ bits is the parity
of its truth table, here even. The Lean proof constructs its coefficients
and verifies the repository's `WeakORPair` predicate. Both rows contain
exactly one binary zero, so the second row is forbidden after the batch.

**`uniform_rule`** now applies to any **one** normalized polynomial rule
correct for every such pair. Some monomial has weight at least $d2^d$.
The product $\prod_{S\subsetneq[d]}(1-u_S^2)$ attains that symbolic cost.
The witnesses have just $d+1$ bits. The conclusion concerns the rule
before substitution. A different rule on each of those small pairs could
exploit the fact that the second row has just one profile.

## Proved — an exact square-complement obstruction without a binary promise

Give each $S\subseteq[t]$ with $h=d-|S|>0$ a private block of $2h$ bits.
Let $G_S$ be the sum of the products of its first and last $h$ bits.
For $h=0$ use zero. Put $F(y,x)=\sum_S y^S G_S(x_S)$. Its degree is $d$,
and $F(y,0)=0$ for every $y$. All translates over the address cube
vanish together exactly when all $G_S$ vanish, by subset inversion.
The common-zero indicator is $\prod_S(1-G_S^2)$. Its top coefficient is
the product of copies of $-2=1$ in $\mathbb F_3$ on disjoint blocks.
Consequently its actual Boolean degree is exactly $2^t(2d-t)$.

There is even a version with **no nonzero common zero** on those bits.
For each $h$, pair the $2h$ bits and form $h$ sums in $\mathbb F_3$.
All sums vanish exactly at the origin. Regard them as coordinates of
an element of the field of $3^h$ elements over $\mathbb F_3$. Take
$G_S$ to be the determinant of multiplication by this element in a
fixed basis. The matrix entries are linear and the determinant has
degree at most $h$. It is nonzero exactly for nonzero elements, since
multiplication by a nonzero field element is invertible. The common-zero
indicator is now literally the origin delta on $2^t(2d-t)$ bits.

This proves tightness for a specified address cube with $F$ alone.
The next argument addresses the freedom to choose pivots.

## Proved — all-pivot degree growth

### A coefficient estimate

Let $g$ be a nonzero ternary function on $p$ Boolean bits. Let $U$ index
a highest-degree nonzero coefficient in its unique multilinear expansion.
Suppose $f$ is an arbitrary fixed function plus a uniform random polynomial
through degree $h\ge1$, independent of $g$. Write
$B=\lfloor(p-|U|)/2\rfloor$. When $B\ge h$,

$$
\Pr[\deg(g(1-f^2))<|U|+2h\ \text{or the product is zero}]
\ \le\ (5/9)^{\binom Bh}.
$$

Split the spare bits into two pools of size $B$. Pair the $h$-sets of one
pool bijectively with those of the other. Expose all coefficients of the
random polynomial except those in these pairs. For each pair $A,C$, test
the coefficient on $U\cup A\cup C$. Only this pair's two unexposed
coefficients $a,c$ can affect that test. Indeed, any other private monomial
uses a variable outside the tested union. The coefficient of $ac$ in the
test is $-2g_U\ne0$. No larger support of $g$ containing $U$ contributes
since $U$ has maximum degree. The $a^2$ and $c^2$ coefficients
are both zero, because multiplying $g$ by one Boolean monomial of degree
$h$ gives degree at most $|U|+h$. Thus the test is bilinear with a
nonconstant slope in $c$. At least two rows have nonzero slope and each
has at least two nonzeros. The tests are conditionally independent, proving
the estimate.

### Random $F$ alone, including adaptive pivots

Take $N=4d2^d$ and a uniform ternary polynomial through degree $d$.
For every $1\le t\le d-2$, every $t$-space $W$ and every coordinate
complement $X$ as above, with positive probability simultaneously

$$
\deg H_W \ge 2^{t+1}(d-t),\qquad F(0)=0.
$$

For a fixed $W,E$, the restriction vector $(F(x+w))_w$ has a uniform
independent random part through degree $h=d-t$ in each slot. Indeed the
linear restriction map contains this entire product space in its image.
Select a slot by the indicator of its $t$ erased bits and supply any
degree-$h$ polynomial on the others, undoing the slot's fixed XOR by
$x_j\mapsto 1-x_j$ on flipped bits. Condition on the coset of this
subspace in the image.

Apply the coefficient estimate successively to the $2^t$ factors,
conditioning on the earlier factors. Until a failure the product is
nonzero. Its degree never exceeds $2d2^t$. Thus each step has
$B\ge\lfloor(N-t-2d2^t)/2\rfloor$, and $\binom Bh\ge\binom B2$ for
large $d$. Count at most $2^{Nt}$ ordered pivot tuples and $2^N$
erasure sets. The union bound over all depths and factors is
$2^{O(Nd)}(5/9)^{\Omega(N^2)}=o(1)$. The additional event $F(0)=0$
has probability $1/3$. Any legal sequence can actually continue to the
stated depth, since a normalized delta on $N-t$ bits would need degree
$N-t>2d2^t$.

At $t=d-2$ this gives degree at least $2^d$ even with optimized pivots.
This argument places **no** low-degree binary constraint on those $F$.

## Proved — a coupled obstruction through logarithmic depth

Here is a different construction for genuine weak pairs. For all sufficiently
large $d$, take the largest powers $L$ of two and $M$ of three at most $d/2$.
Set

$$
n=LM-1,\quad T=\lfloor\log_2 d\rfloor-9,\quad
\ell=4(T+2)(\lfloor\log_2(n+1)\rfloor+3),\quad N=n+\ell .
$$

There exist pairs on $N$ bits with both degrees **at most** $d$ and binary
degree **exactly** $d$ such that for every legal $W,E$ of dimension
$1\le t\le T$,

$$
\deg q_W=d-t,\qquad
\deg H_W\ge 2^{t+1}(d-\ell-2t).
$$

Every nonzero ternary profile occurs on a forbidden row for that very
batch. Thus replacing $H_W$ by **any** normalized local rule, chosen after
seeing the pair and pivots, has the same degree. As $\ell+2T=o(d)$, this
is a $(1-o(1))2^t$ lower factor relative to the initial degree, which is
at most $2d$. There are legal pivots at each step since
$2d2^T\le d^2/256<n-T$ for large $d$. A nonzero pivot in the support
of the current product extends the legal space. The ordinary upper bound at
the previous step is $2^t d$, so the ratio per step is at least
$2(1-(\ell+2t)/d)$.

### Construction

Use $\ell$ tag bits $z$ and $n$ data bits $x$. Specifying separate
polynomials of data degree $\le D=d-\ell$ on each tag costs at most $d$
overall, via the multilinear indicators of the tags. Use four kinds of tags.

1. At zero use the BBR pair
   $q=[L\nmid |x|]$, $F=[M\nmid |x|]$. Its only common zero is the origin.
   The data degrees are at most $L-1,M-1$. For a prime power $p^a$, the
   divisibility indicator is $\sum_{j=0}^{p^a-1}(-1)^je_j$ in characteristic
   $p$. Its value is periodic with period $p^a$ by
   $(1+X)^{p^a}=1+X^{p^a}$ and the binomial identity on the first period.
2. At the all-ones tag use $F=1$ and a uniformly random binary $R$ through
   degree $D$.
3. A special tag has a color specifying an assignment on at most $T$
   coordinates among **all $N$ bits**, and a sign $\alpha\in\{1,2\}$.
   Place the tag so it obeys the tag part of its assigned pattern.
   Write $A$ for the indicator of the data part. Use $q=1-A$ and
   $F=\alpha A+(1-A)G_z$ with independent uniform ternary polynomials
   $G_z$ through degree $D-T$.
4. All remaining tags are neutral with $q=1$ and independent uniform
   ternary $F=G_z$ through degree $D$.

Every branch satisfies validity by construction. There are at most
$2(T+1)(2N)^T$ colors. Give each color $2^{T+2}$ distinct tags, with the
property that all unordered pairs of distinct nonneutral tags have
different XORs. Start with the two reserved tags. With $j$ tags already
used, at most $j+j^3$ choices are forbidden, counting used tags and XORs
of triples of old tags. Each assignment admits at least $2^{\ell-T}$
possible tags. Indeed, for $J=2+2^{T+2}\cdot 2(T+1)(2N)^T$,
$\log_2(J^3+J)\le 3T\log_2 n+O(T+\log T)<\ell-T$ for large $d$.
Greedy placement therefore works. Also $J2^T<2^\ell$, so every tag
subspace of dimension at most $T$ has a coset containing only neutral tags.

### Why all binary degrees fall by exactly one per step

The only possible degree-$d$ terms of $q$ are the product of all tag
bits times the random degree-$D$ part of $R$. The top multilinear form of
a binary polynomial is alternating under polarization. In detail,
taking one difference of a squarefree monomial of degree $j$ has
degree-$(j-1)$ part given by deleting one variable and multiplying by
the corresponding direction coordinate. Iteration gives determinants
of the deleted-coordinate minors, since signs disappear in characteristic
two. Equivalently, this is contraction of an exterior form.

For fixed $W$, take a basis starting with $a$ pure tag directions and
then $t-a$ directions whose data projections are independent. In the
degree-$(d-t)$ part of the difference, the component of tag degree
$\ell-a$ is the nonzero contraction of the tag volume form by the first
$a$ directions times the contraction of the random data form by the
remaining projections. No other terms have that tag degree. After a
linear change of data basis, the latter contraction has
$\binom{n-t+a}{D-t+a}$ independent fair coefficients. Thus the probability
of its vanishing is at most $2^{-\binom{n-t}2}$ for large $d$. The union
over all spaces still tends to zero. The difference is constant along
$W$, so restriction to a linear complement preserves degree. Indeed the
full function is recovered from its restriction by linear projection.

### Why the product stays expensive

For fixed $W,E$ let $B$ be the image of $W$ on the tags. Choose an
entirely neutral coset of $B$ and fix the tags of $x\in X$ to a
representative with erased tag bits zero. Such a representative exists
because $W$ projects onto the erased coordinates. At least $n-t$ data
bits remain free. Within any one tag, the erased data coordinates
distinguish all its slots. The same interpolation argument as for
random $F$ therefore supplies independent random parts through degree
$h=D-t\ge D-2t$. The coefficient estimate applies, with
pool size at least $\lfloor(n-t-2d2^t)/2\rfloor=\Omega(n)$, and gives
the claimed lower bound. Even after the union over all pivot tuples,
erasures and factors the failure probability tends to zero.

### Why a local refit cannot help on these pairs

Fix $W,E$ and a prescribed nonzero vector $u$ in $\mathbb F_3^W$.
Choose a slot $w_\star$ with $u_{w_\star}\ne0$. Choose the color assigning **all erased
bits** their values in $w_\star$, and prescribing $\alpha=u_{w_\star}$.
Among its copies choose a tag $z_\star$ with no other
nonneutral tag in $z_\star+B$. For each nonzero difference in $B$ at most
two nonneutral tags collide, so fewer than $2^{T+2}$ copies are excluded.

Fix the input tag to $z_\star+\pi_{\rm tag}(w_\star)$. The placement requirement
on $z_\star$ ensures that this representative has its erased tag bits zero.
Now exactly one slot hits the
test $A$, since the erased bits distinguish the slots. There is precisely
one binary zero, that slot has value $u_{w_\star}$, and all other entries
come from independent random polynomials or different evaluations of the
same random polynomial. The coset avoids tag zero, so the row is off-origin.

Choose $c=\lfloor d/2\rfloor$ free data bits and vary them over their
whole cube. All random slot values at these $2^c$ rows are jointly
independent and uniform. In each tag we may interpolate arbitrary values
on the erased data bits and the $c$ varying bits, of cost at most
$t+c\le D-T$. The chance of missing the target on all rows is at most

$$
(1-3^{-(2^t-1)})^{2^c}\le \exp(-2^c/3^{2^t-1}).
$$

Since $2^t\le d/512$, the exponent in magnitude grows exponentially in
$d$. This dominates the logarithm of the number of choices of $W,E,u$,
which is $O(NT+2^T)$. The joint success probability is positive.


## Proved — first-step symmetric counterexamples

For the BBR construction above, take $N=LM-1$, $L=2^s\ge4$,
$M=3^j\ge3$. The binary and ternary indicator degrees are $r=L-1$
and $K=M-1$. The binomial expansion given above has nonzero top
coefficient. A legal first pivot has weight $a$ a positive multiple
of $M$. Write $i,j'$ for the numbers of ones in its moved and
unmoved coordinates after erasing one moved bit. Then

$$
P(x)P(x+a)=[M\mid i+j'][M\mid a-i+j']=[M\mid i][M\mid j'] .
$$

Both groups have size at least $M-1$, giving exact degree $2K$.
The top binary layer of $q$ is $e_r$. For a surviving $(r-1)$-set
$B$, the derivative coefficient is the parity of $a-|B\cap
\mathrm{supp}(a)|$, where the pivot vector here is identified with
its support. Exchanging one moved and one unmoved survivor changes this
parity, so the degree is exactly $r-1$. This includes infinitely many
examples with comparable degrees, by taking the least power of two above
each $M$. A second pivot supported in a single remaining group of size
at least $M$ can split just that group, giving cumulative degree $3K$.
The first-step obstruction alone does not iterate.

## Proved — when a worse product gives a better refit

For the $L=4$ family take two pivots $a,b$ of weight $2M$ with intersection
$M$. Erase a bit of $a\setminus b$ and then one of $b\setminus a$.
Every nonzero vector of their span has weight $2M$, so the batch is
legal. For each of the four membership cells let $s_{ij}$ denote its
weight in the input. The four translated divisibility constraints are
equivalent to $M\mid s_{ij}$ for every cell. Indeed, the original total
is zero modulo $M$, and the sums on $a,b,a+b$ must then be zero because
two is a unit. These three equations recover the three nontrivial
cell sums, and the total gives the last. The cell lengths are
$M-1,M-1,M-1,M$, so the product has degree $4(M-1)=4K$.

Yet the descended binary polynomial is parity on all $p=4M-3$ free bits.
It is linear with zero constant term. For a surviving coordinate $i$,
the coefficient from the cubic top layer is, modulo two,
$$
(|a|-a_i)(|b|-b_i)-(|a\cap b|-a_i b_i)=1.
$$
On even inputs the characters $\chi_S(x)=\prod_{i\in S}(1-2x_i)$ agree
with their complements. In the Fourier expansion of the origin delta
pairing complementary terms therefore gives the separator

$$
2^{1-p}\sum_{|S|\le(p-1)/2}\chi_S(x).
$$

It has degree at most $(p-1)/2=2K$, and
`evenCubeOriginIndicator_degree_ge` in `EvenCube.lean` gives the matching
lower bound. This saves half the product degree. It uses a property of
the descended binary zero set, outside the translated-value model.

**Checked.** With $M=3$ and zero-based bit indices, take
$a=\{0,1,2,3,4,5\}$ and $b=\{1,2,3,6,7,8\}$, erasing 0 and 6.
The degree-four refit is $1-e_2+e_3+e_4$ on the remaining nine bits.
All eight two-step orbits at $N=11$ give either (product, optimum)
$=(6,6)$ or $(8,4)$. The test also verifies the parity reduction and
the character sum for $M=9,27$. This example gives no repeated saving
for growing binary degree.

## Checked — reproducible tests

Run `python3 -B experiments/xor_cost.py` from the repository root. It
regenerates its `XOR/` entries in [decision.tsv](decision.tsv) and leaves
the earlier rows intact. All ranks and degrees use finite-field arithmetic.

* **Symmetric and BBR.** Eight cases up to $N=431$. The first pass
  enumerates every pivot up to permutation of coordinates. In the signed
  version use the least nonzero ternary digit of the weight modulo $M$,
  with value zero on multiples of $M$. The zero set stays fixed. Every
  tested first pivot realizes all eight nonzero signed pairs on forbidden
  rows. The signed profile check also covers the full grid of five binary
  powers from 2 through 32 and three ternary powers from 3 through 27. For $N=5,11$ an unrestricted refit over all ternary monomials
  still has minimum degree four for every first pivot. Second-step
  entries record the exact block sizes and cumulative product cost.
* **Random binary polynomials.** The seed is 8162026. For each $N=6$
  through $10$, first fit a partner by ternary elimination. All 136
  tested pivot/erasure pairs dropped the binary degree by one. The initial
  indicator degrees were $6,7,8,9,9$. Cube dimension already caps the
  product in these tests, so these cases are not evidence of asymptotic
  doubling. For $N=7$ all 74 pivots had product degree five or six and
  free refit degree three. The script also tests 114 pivot/erasure pairs
  in a small tagged example. This example is separate from the large
  probabilistic construction.
* **Full batches.** Exhausted $2,26,2186$ nonzero live profiles at
  $d=1,2,3$. Verified the independent-block top coefficient by full tables
  up to 16 data bits and by factorization through $d=t=16$. Checked norm
  blocks for $h=1,\ldots,4$ by direct determinants and truth tables.
* **Probability estimates.** Checked all nine coefficient choices in
  each of 30 small trials, and the integer inequalities for the union
  bounds at five uncoupled and four coupled parameter choices. These are
  arithmetic checks, not enumeration of the large random instances.

## Open — the missing mechanism

The symbolic example forces uniform rules across pairs. The logarithmic
construction handles adaptive pivots and pair-dependent **local** rules,
but it has only quadratic arity and the proof uses $2^t\ll d$.
The random construction at exponential arity uses the ternary side alone.

A free refit on $Z(q_W)$ can depend on $x$ and on the rest of the instance.
A rank method may also mix rows or multiple different spaces $W$ instead
of computing one function of one row of translated values. Neither is
forced to reproduce $H_W$. A route to a better exponential base still
needs a quantitative guarantee of such savings over a linear fraction
of the binary degree, or another use of the joint weak-OR promise.
