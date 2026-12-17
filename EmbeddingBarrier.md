# Which embedded zero sets can witness large origin degree?

**Proved in Lean.** At $N=2^d$, one binary degree-$\le d$ polynomial
with $q(0)=0$ simultaneously defeats **every union of weight layers**
on **every placement of disjoint nonempty blocks** as a certificate of
ternary origin degree greater than $2d$. There is a separate obstruction
to embedding the zero sets of other binary polynomials. At sufficiently
large block counts, a contained degree-$\le d$ zero set must equal the
entire restricted zero set. The finite test is formalized in Lean.
A paper estimate shows that $M\ge25d$ suffices for $d\ge5$.

**Open.** These are obstructions to a proof strategy. They do not give
a low-degree ternary separator on the host zero set, or a weak-OR pair
of exponential arity. The universal growing-degree problem remains open.

## Proved in Lean — the general counting bound

Write $o(S)$ for the least degree of a ternary multilinear polynomial
equal to one at the origin and zero elsewhere on $S$, where $0\in S$.
The degree includes the first separating degree. The largest annihilating
design degree would be one less. Put

$$
B(k,d)=\sum_{i=1}^d\binom{k}{i}.
$$

The [first Lean file](Mod6WeakOR/EmbeddingBarrier.lean) uses subsets of
coordinates as Boolean vectors and calls this function `budget`.

1. If $o(S)\ge k>0$, some $k$ coordinates are shattered by $S$. Every
   bit pattern on them occurs as a projection of some point of $S$.
   Indeed, if $T$ is not shattered, take a missing pattern $U\subseteq T$.
   On $S$, the product of the bits in $U$ times the complemented bits
   in $T\setminus U$ vanishes. Expanding expresses the monomial on $T$
   in terms of monomials on proper subsets. Induction puts the origin
   delta in the span of monomials of degree at most the VC dimension.
   This proves `origin_le` and `shatter_of_origin`.
2. Draw independent uniform binary coefficients on all nonempty
   monomials of degree at most $d$. For any fixed $S$ shattering $T$
   of size $k$, the probability that $q$ vanishes on $S$ is at most
   $2^{-B(k,d)}$. Fix the coefficients outside the monomials in $T$.
   For each nonempty $U\subseteq T$ with $|U|\le d$, choose a point
   projecting to $U$. Its vanishing equation determines the coefficient
   on $U$ given the ones on smaller subsets. This gives `recover` and
   `vanish_bound`. No independence of the point evaluations is assumed.
3. Consequently for **any** family of fewer than $2^{B(k,d)}$ candidate
   sets fixed before $q$ is drawn, there is one $q$ for which every
   contained candidate has $o(S)<k$ (`origin_menu`). The candidate can
   be selected after seeing $q$. What matters is the number of possible
   outputs, including all placement choices. Even a family of irregular
   shapes is subject to this bound.

This last statement applies to actual images in the ambient cube.
For disjoint blocks, selecting one index per block transfers shattering.
Moreover a nonempty disjoint-block embedding preserves origin degree
exactly. Pullback just identifies variables and sets unused bits to zero.
In the reverse direction one may use a representative of each block.

## Proved in Lean — all symmetric patterns at once

A placement on $M$ blocks costs at most $(M+1)^N$ choices, since
a coordinate is unused or belongs to one block. The allowed weights
can be any subset of $\{0,\ldots,M\}$. The entire count for $0\le M\le N$
is at most $(N+1)^{N+1}2^{N+1}$. If this is less than $2^{B(k,d)}$,
`all_layers` finds one $q$ with no contained symmetric pattern shattering
$k$ blocks. For $3\le d$ and $N\le 2^d$ one can take $k=2d+1$,
using $B(2d+1,d)=4^d-1$. This is `logarithmic_barrier`.

Specifically, the multiples-of-$m$ pattern can complete an arbitrary
choice on $M-m+1$ blocks by adding between zero and $m-1$ of the rest.
Thus `moduli_barrier` gives **$M<2d+m$** for every $m\ge1$ on the same
host. Even weight allows at most $2d+1$ blocks. This argument needs
no assumption about $m$ modulo three.

## Proved in Lean — lower degree and same degree

A nonzero binary word of degree at most $e$ on $M$ bits shatters at
least $M-e$ coordinates on its support. For a polynomial, choose a
maximum-degree monomial. Summing over its variables in characteristic
two gives its nonzero coefficient regardless of the remaining bits.
Apply this to $1+p$ for the zero set of $p$ (`zeros_shatter`).
Counting the $2^{B(M,e)}$ zero-constant choices of $p$ yields
`lower_degree_barrier`. For fixed $M,e$ and all placements, one $q$
admits **none** of these zero sets if

$$
B(M,e)+N\log_2(M+1)<B(M-e,d).
$$

At $e=d$ this comparison is inconclusive. The
[second Lean file](Mod6WeakOR/BiasedBarrier.lean) uses the fact that
**proper containment would create a sparse binary word**.

* A low-degree word is defined by zero parity on every translated
  coordinate cube of dimension greater than $d$. Restricted polynomial
  supports and their complements have this property. It is also
  preserved by disjoint unions. The directions of a largest odd cube
  have a shattered complement (`LowWord.shatters`).
* Let $L=1+B(M,d)$ be the radius-$d$ Hamming ball size.
  The word is determined by its values on any translated ball
  (`trace_injective`). Outside the ball use cube parity to recover
  values in increasing Hamming distance. A word of density at most
  $1/3$ has at most $L/3$ ones on some translated ball by averaging.
  This gives at most $2^M V$ sparse words, with
  $V=\sum_{j\le L/3}\binom Lj$. Including complements doubles the count.
* Apply the counting bound to the nonempty words on that list. If
  $2^{M+1}V(M+1)^N < 2^{B(M-d,d)}$, then for the resulting $q$ every
  nonempty low-degree word inside its restricted zeros has density
  strictly between $1/3$ and $2/3$ of the **whole block cube**.
  This includes the restricted zeros themselves. If the containment
  were proper, the discarded part would be a second nonempty
  low-degree word. Two densities greater than $1/3$ cannot fit in
  a host of density less than $2/3$. See `no_proper_word`.

For convenient integer arithmetic, `volume_bound` proves
$V^{600}\le2^{551L}$ using the binomial theorem with weights
$2^{L-j}$ and $3^{200}\le2^{317}$. With $M+1\le 2^\ell$,
`explicit_barrier` proves the same-degree conclusion under

$$
600(1+M+\ell N)+551L < 600 B(M-d,d).
$$

The two tests above apply to a specified block count. We next
strengthen the second one to handle all sufficiently large block
counts at once. The witnesses for different theorems can differ.

## Proved in Lean — a linear-scale obstruction via the full support size

[SupportRank.lean](Mod6WeakOR/SupportRank.lean) strengthens the
previous test. Write $P=2^M$, $L(m,d)=1+B(m,d)$ and $L=L(M,d)$.
Let $R(s,k)$ count the integers in $[0,s)$ with fewer than $k$ one-bits.

**Interpolation.** On any set of $s$ Boolean points, degree-$\le d$
binary polynomials, including constants, give at least
$2^{R(s,d+1)}$ distinct evaluations. This bound is sharp on the first
$s$ bit strings in integer order. Their supports form a down-set.
Only monomials in the down-set can contribute and evaluation is triangular.

To prove the lower bound, split on a nonconstant coordinate into
parts of sizes $a\ge b>0$. Choose a word on the larger part, then
add an independent degree-$(d-1)$ word gated by the literal selecting
the smaller part. Distinct pairs remain distinguishable. The needed
inequality is
$$
R(a+b,k)\le R(a,k)+R(b,k-1).
$$
Split even and odd integers in each prefix. For $a=b$ this gives
equality. Otherwise induction handles the two pairs of half-sized
intervals. In the odd-odd case use that increasing $k$ can only
increase the increment $R(n+1,k)-R(n,k)$. See `prefix_delta`,
`prefix_add` and `rank_by_size`. In particular $R(2^j,d+1)=L(j,d)$.
The same reasoning applies to any embedded support since disjoint
nonempty blocks preserve its cardinality.

**Counting.** For a fixed support of size $s$, the probability of
vanishing is at most $2^{1-R(s,d+1)}$. The factor two accounts for
the zero constant. In `bad_product` this follows by adding the separated
words to every vanishing polynomial. All sums are distinct, and every
sum is determined by its ball trace. By averaging over translated balls
as above, the number of words of size $s$ is at most $P V_s$ where
$$
V_s=\sum_{jP\le L\min(s,P-s)}\binom Lj.
$$
For $s>P/2$ encode the complement. Nonempty supports have size at
least $2^{M-d}$ by shattering, with natural subtraction in Lean.

**Simultaneous finite test.** `SizeTest N M d` asks that
$$
2(P+1)(N+1)P V_s(M+1)^N < 2^{R(s,d+1)}
$$
for every $2^{M-d}\le s\le P$ with $3s\le P$ or $3s\ge2P$.
The factors $P+1$ and $N+1$ pay for all support sizes and block counts.
One $q$ works for **every passing $M\le N$ simultaneously** and every
placement. On these block cubes the only nonempty degree-$\le d$ support
inside the zeros is the entire restricted zero set, whose density lies
strictly between $1/3$ and $2/3$ (`size_no_proper_word` and `support_barrier`).
Even equality is impossible one degree lower when $M\ge d$.
Such a support would have two different points and a separating
coordinate would split it into two admissible pieces (`support_lower`).

If all $M>K$ through $N$ pass, `proper_origin_cap` bounds the ternary
origin degree of every **proper** embedded word through zero by $K$.
This permits choosing both the blocks and the word after seeing $q$.
An arbitrary subset with high binary indicator degree or a certificate
using the entire restricted host is outside the conclusion.

## Proved on paper — why $25d$ blocks suffice

Assume $d\ge5$ and $25d\le M\le N\le2^d$.
For $s\ge P/4$ use $t=2$. Otherwise choose $3\le t\le d$ with
$2^{-t}\le s/P<2^{1-t}$. Then $R(s,d+1)\ge L(M-t,d)$.
For the exceptional densities in the test, $\log_2 V_s\le u_t L$ where

$$
u_2=551/600,\qquad u_3=13/16,\qquad
u_t=(t+1)/2^{t-1}\quad(t\ge4).
$$

The first bound was proved above. For $t=3$ use the binomial theorem
with weights $3^{L-j}$ and $3^{12}\ge2^{19}$. For $t\ge4$ put
$h=2^{t-1}$ and bound the partial sum by
$h^{L/h}(1+1/h)^L$, using $(1+1/h)^h<4$.

For $j\le d$, removing one coordinate at a time gives
$\binom{M-t}j/\binom Mj\ge(23/24)^t$ since $M-t+1\ge24d$.
At $t=2$ the difference $(23/24)^2-u_2$ is $1/14400$.
The relative gap only increases since $u_{t+1}/u_t\le23/24$.
Consequently
$$
L(M-t,d)-u_t L \ \ge\ L(M-t,d)/14400 \ \ge\ 24^d/14400.
$$
Here $\binom{M-t}d\ge((M-t)/d)^d$. All other factors in the test
cost at most
$2M+2+(d+1)+N\lceil\log_2(M+1)\rceil\le(d+3)(2^d+1)$ bits.
This is less than $24^d/14400$ at $d=5$ and the comparison improves
at each step. Thus **one polynomial caps the ternary origin degree of
every proper degree-$\le d$ embedded support at $25d-1$**.
The finite implication is in Lean. The dyadic and asymptotic estimates
in this section are separate paper arguments.

## Proved on paper — the half-degree case

For $N\le2^d$, $8d\le M\le N$ and $e=\lfloor d/2\rfloor$ the
lower-degree test holds for all sufficiently large $d$. With $x=M/d$,
$B(M-e,d)\ge(x-1/2)^d$, while
$1+B(M,e)\le(6x)^{d/2}$. For the latter bound, weight the binomial
sum by $(d/(2M))^j$ and use $(1+d/(2M))^M\le\exp(d/2)$.
The ratio $(x-1/2)^2/(6x)$ exceeds one uniformly for $x\ge8$.
The placement term is at most $(d+1)2^d$.

## Checked — finite thresholds

The table uses $N=2^d$. The first column of bounds uses the sufficient
test $(N+1)(d+2)<B(k,d)$ and reports $k-1$. Other columns give the first
$M$ passing each sufficient inequality, with
$\ell=\lceil\log_2(M+1)\rceil$. The last two columns compare the original
shattering test with the improved rank test using the dyadic bounds above.
Neither test asserts an optimal threshold.

| $d$ | Origin cap, symmetric images | $e=\lfloor d/2\rfloor$ | $e=d-1$ | Same degree, shattering | Same degree, rank |
|---:|---:|---:|---:|---:|---:|
| 5 | 8 | 10 | 20 | — | — |
| 8 | 11 | 17 | 43 | — | 192 |
| 12 | 15 | 24 | 83 | 1701 | 288 |
| 16 | 20 | 32 | 134 | 3020 | 384 |
| 32 | 37 | 67 | 425 | 12051 | 767 |
| 64 | 70 | 136 | 1392 | 48141 | 1535 |

Full [thresholds](experiments/embedding_bounds.tsv) come from
[integer arithmetic](experiments/embedding_bounds.py).

## Checked — targeted minimization

The [census](experiments/origin_census.tsv) reports **exact scores**
for each winning polynomial. Minima are certified for the stated
exhaustive families only. The [C++ search](experiments/origin_search.cpp)
and [Python cross-check](experiments/embedding_search.py) use separate
elimination procedures over $\mathbb F_3$.

For blocks of sizes $b_i$, the binary ANF basis consists of
$\prod_i e_{a_i}(x^{(i)})$ with $1\le\sum a_i\le d$.
Require degree exactly $d$, failure of global permutation symmetry, and a
connected interaction hypergraph. The last condition excludes XORs of
polynomials on a disjoint partition. The stricter census below also requires
that every bit appears in a zero and every pair of declared blocks has a
transposition changing the polynomial.

| $N$ | Exact swap classes | $d=2$ | $d=3$ | $d=4$ |
|---:|---|---:|---:|---:|
| 11 | 5,5,1 | 5 | 3 | 2 |
| 17 | 8,8,1 | 7 | 5 | 4 |
| 23 | 17,5,1 | 8 | 6 | 5 |
| **32** | **26,5,1** | **14** | **8** | **7** |
| 35 | 26,8,1 | 16 | 9 | 8 |
| 35 | 17,17,1 | 15 | 9 | 8 |
| 44 | 26,17,1 | 18 | 11 | 9 |
| 53 | 26,26,1 | 20 | 14 | 13 |

For an explicit strict quartic winner on 32 coordinates, use two blocks
$x,y$ of sizes 26 and 5 and one bit $z$. Let $E=e_1+e_2+e_3$ on the
combined 31 bits. Then the binary polynomial
$$
q=E+z(1+E)+e_1(x)e_3(y)+e_3(x)e_1(y)
$$
has $o(Z(q))=7$. This is mask 7274495 in the census. All winning ANFs
are listed explicitly. A digit string such as `121` denotes
$e_1(x)e_2(y)z$. The mask uses increasing total degree followed by
lexicographic order, omitting the constant.

### Why the small matrices certify unrestricted ternary degree

The chosen block sizes have $\binom{b_i}{j}\ne0\bmod 3$ for **every**
$j$. The scripts check this. Average the value of a putative separator
over the strings at weight vector $w$. Every denominator is invertible.
The average of a monomial selecting $t_i$ bits in block $i$ is
$$
\prod_i \binom{w_i}{t_i}/\binom{b_i}{t_i}.
$$
This follows by counting containments. The denominators are column
scalars. Conversely $\prod_i\binom{w_i}{t_i}$ is realized by the
corresponding product of elementary symmetric polynomials. Thus the
small evaluation matrix retains the first separating degree even when
arbitrary asymmetric separators are allowed. No division by a factorial
of a group order is involved.

C++ eliminates all non-origin rows with low-degree columns first. The
first pivot of the residual origin row is exactly the first separating
degree. Python inserts columns by increasing degree and checks when
the unit vector at the origin enters their span. All 83 winning scores
agreed. For a singleton last bit, write $q=q_0+zq_1$. Restriction gives
$o(Z(q_0))\le o(Z(q))$ and multiplying a separator by $1-z$ gives the
reverse inequality up to one. In `lift` mode every possible $q_0$ is
scored, including lower degrees. A branch is skipped only if its lower
bound cannot improve the incumbent. The column `rows_solved` counts
actual full candidates solved, excluding prefix work. The file also
includes sampled families with 5000 draws per degree, where the column
`minimum` means best observed. For example the strict 26,2,2,2 samples
gave 14, 10 and 9 at $N=32$.

### Beyond permutation classes

At $N=6,d=2$ the unrestricted singleton-block census evaluated all
1,709,054 connected nonsymmetric exact quadratics and found minimum 2.
The [irregular search](experiments/irregular_origin.py) rejects every
single transposition symmetry and uses random restarts, perturbed layer
seeds and local monomial flips. Best observed scores, each checked by
an independent rank computation at the optimum and the preceding degree,
were $(3,3,3),(4,3,3),(4,3,4),(5,4,5)$ at $N=7,8,9,10$ in degree order
2,3,4. These are heuristic results.

**Proved on paper and checked on instances.** To also get exact scores
without any swap symmetry at larger $N$, let $x$ have $N-1$ bits and set
$q(x,z)=E(x)+zR(x)$ with $E=e_1+e_2+e_3$. Choose $R$ of degree $d-1$
vanishing on unions of a fixed collection of $m=\lfloor(N-1)/4\rfloor$
disjoint four-bit blocks. The script enforces those linear constraints
on random coefficients and checks all swaps and connectivity. On the
$z=0$ face the zeros have weights divisible by four. There is a symmetric
degree-$m$ separator on this face. The substitution $w=4j$ in
$\binom{w}{i}$ is triangular in the binomial basis of $j$, with diagonal
$4^i$ by expanding $((1+X)^4)^j$. Multiply by $1-z$ for an upper bound
of $m+1$. The union cube with $z$ free gives the matching lower bound
by the alternating sum. This subcube is only used to score constructed
examples. The general obstruction makes no such assumption.

The [saved instances](experiments/irregular_origin.tsv) have scores
8, 9 and 10 at $N=32,36,40$, respectively, for **each** of degrees 3
and 4. The file records nonzero monomial masks in hexadecimal, with bit
zero the first coordinate. The planted rows store only $R$.

## Checked — a direct test for proper embedded words

For a placed polynomial $g$, take the binary evaluation matrix through
degree $e$ on the **nonzeros** of $g$. Its kernel consists precisely
of polynomial functions of degree at most $e$ supported inside $Z(g)$.
At $e=d$ it contains $1+g$. A second independent vector is equivalent
to a nonempty proper word through the origin. If that vector misses
the origin, add $1+g$ to complement its support inside the host.

[The kernel experiment](experiments/word_search.py) samples one random
placement per seeded host. The hosts are random degree-$\le d$ ANFs at
$N=2^d$. The table counts placements, not distinct hosts across rows.

| $d$ | $M$ | Proper word found | Trials |
|---:|---:|---:|---:|
| 3 | 7 | 16 | 24 |
| 3 | 8 | 0 | 12 |
| 4 | 9 | 11 | 20 |
| 4 | 10, 11, 12 | 0 | 20, 16, 12 respectively |
| 5 | 11 | 3 | 6 |
| 5 | 15 | 0 | 3 |

None of the 113 placements had a nonzero kernel vector through $d-1$.
At $M=2d+1$, 30 of 50 placements had a proper degree-$d$ word.
At $M>2d+1$, none of 63 did. For each success the script scored one
proper support by ternary elimination. It tied the host origin degree
7 times and had a lower degree 23 times. The support was not optimized.
[Raw rows](experiments/word_search.tsv) include the placement and seed.

### Checked — whole restricted host versus binary kernel

The same runs score $Z(g)$ over $\mathbb F_3$ for all $M\le12$.
For $(d,M)=(3,8),(4,10),(4,12)$ every sampled host had kernel dimension
one and origin degree $M/2$, in 12, 20 and 12 trials respectively.
At $(4,11)$ all 16 had dimension one, with degree five in seven cases
and six in nine cases. The three $M=15$ placements only have binary
scores.

[Symmetric controls](experiments/word_controls.tsv) use $g=e_1+\cdots+e_d$.
At $M=12$ and $d=2,3,4,7$ the kernel dimensions were all one while
the ternary scores were $5,3,4,1$. In particular the quartic differs
from the random quartics at exactly the same arity and degree.

**Proved on paper.** For $m=2^s$, $d=m-1$, $M\ge m$, this control
has zeros at weights divisible by $m$. Indeed the parity of
$\binom{w}{j}$ is one exactly when the one-bits of $j$ occur in $w$,
by expanding $(1+X)^w$ in characteristic two. Thus $1+g$ is supported
on the claimed weights. Every word in the kernel is determined by
its trace on the radius-$d$ ball, which meets the support only at zero.
The kernel therefore has dimension one. Yet the origin degree is
$\lfloor M/m\rfloor$ by the weight-layer result. Thus kernel dimension
one alone cannot force a uniform positive fraction of $M$ as $d$ grows.

### Checked — adaptive placement

[Paired runs](experiments/adaptive_placement.py) used the same eight
quartic hosts on 16 variables, seeds 21500 through 21507. At each
block count both methods began at the same placement and tried 128
distinct partitions per host per method, identifying block relabelings.
The sampler uses all coordinates. The adaptive search restarts every
32 trials, moves one coordinate or swaps two and keeps proposals
improving or tying the best pair of kernel dimension and negative
nonzero row count since the restart.

| Blocks | Random hits | Adaptive hits | Maximum kernel dimensions, random and adaptive |
|---:|---:|---:|---:|
| 9 | 550 / 1024 | 858 / 1024 | 41, 45 |
| 10 | 0 / 1024 | 0 / 1024 | 1, 1 |

At nine blocks one proper word from each winning placement had ternary
origin degree four in all 16 runs. [Recorded results](experiments/adaptive_placement.tsv)
include the winning labels. Trials are correlated, and these are search
counts without an inference about untested partitions.

## Proved and checked — the kernel-one acid test

**Checked.** [The test](experiments/kernel_acid.py) examined every
nontrivial arity $2(d+1)\le M\le16$. At each arity it tested all
$2^d$ symmetric coefficient choices, eight random ANFs and eight
perturbations of elementary symmetric sums. These are trials and
may repeat a polynomial. The script tests the conclusion first,
using ternary row elimination at degree $\lfloor M/(d+1)\rfloor-1$.
A pivot on the constant column after eliminating higher columns
expresses the origin row as a combination of non-origin zero rows.
Such a certificate works for every binary nullity. The script computes
the binary nullity on any failure and on one random control per row.

| $d$ | $M$ | Trials | Ternary violations | Nullity-one controls |
|---:|---:|---:|---:|---:|
| 2 | 6–16 | 220 | 0 | 10/11 |
| 3 | 8–16 | 216 | 0 | 9/9 |
| 4 | 10–16 | 224 | 0 | 7/7 |

[Results](experiments/kernel_acid.tsv) can be regenerated with
`python3 -B experiments/kernel_acid.py`. For $M<2(d+1)$ the target
is at most one. When it is one, $M>d$ and $1+g$ cannot be the delta
function at zero, which has binary degree $M$. Thus there is a
second zero, so a constant ternary polynomial cannot separate.

**Proved for every quadratic.** In [KernelAcid.lean](Mod6WeakOR/KernelAcid.lean),
`Embedding.quadratic_origin` gives $o(Z(g))\ge\lfloor M/3\rfloor$
without a kernel assumption. Let $P$ separate in degree $k$ and suppose
$M\ge3k+3$. Call $a$ active if $a\ne0$ and $P(a)\ne0$. Write $T_a$
for the support of the linear form $B(a,x)=g(x+a)+g(x)+g(a)$ and
$w_a=|T_a|$.

* For every active $a$, $g(a)=1$. Erase one coordinate where $a$
  is nonzero, fixing that bit of $x$ to zero. On this face
  $P(x)P(x+a)$ vanishes when $B(a,x)=0$ except at zero, because the
  two binary values differ and $x+a\ne0$.
* Split $T_a$ into two nearly equal sets $U,V$. The ternary sum
  $(-1)^{\sum_U x_i}+(-1)^{\sum_V x_i}$ vanishes when $B(a,x)=1$
  and is nonzero at zero. Its degree is at most $\lceil w_a/2\rceil$.
  Multiplying gives a delta on the erased face. Hence
  $M-1\le2k+\lceil w_a/2\rceil$, forcing $w_a>2M/3$.
* Some active $a$ exists, since otherwise $P$ itself is a delta.
  The product on the erased face has degree at most $2k<M-1$,
  so it is also nonzero at some $b\ne0$. Then $a,b,a+b$ are all
  active. Bilinearity gives $T_{a+b}=T_a\mathbin{\triangle}T_b$,
  so their three weights sum to at most $2M$, a contradiction.

**Proved reduction for every degree.** The binary kernel on
$\{g=1\}$ consists of low-degree words supported inside **$Z(g)$**.
It includes $1+g$. Given an independent word, add $1+g$ if necessary
to obtain a word $h$ containing zero with proper support. Set $p=1+h$.
Then $p(0)=0$ and $Z(p)\subsetneq Z(g)$. Minimize among such zero
sets. The resulting kernel has dimension one by the same argument.
Every separator of the larger set restricts, giving
$o(Z(g))\ge o(Z(p))$. `Embedding.minimal_reduction` formalizes
the minimization and monotonicity in the equivalent minimal-zero-set
formulation. Minimizing the ones of $g$ would enlarge the zero set
and reverse the useful inequality.

**Open.** This makes the kernel-one conjecture equivalent to the
unconditional bound at the same $M,d$. The quadratic proof uses
linearity of the polar form, which fails for higher degrees.

## Open — higher degrees

At any **fixed** binary degree $d$, the earlier
[separator bound](CubicDesign.md) already implies $o(Z(q))\ge
\lceil(N-d)/2^d\rceil$. An $o(\sqrt N)$ family with fixed $d$ is
impossible. Small scores at small arity cannot establish an asymptotic
exception. The growing-degree question is separate.

The key remaining case is **the whole restricted host**.
For $d\ge3$ the conjecture under test is
$$
\dim_{\mathbb F_2}\ker A_d(\{g=1\})=1
\quad\Longrightarrow\quad
o(Z(g))\ge \lfloor M/(d+1)\rfloor .
$$
Here $A_d$ uses all binary monomials through degree $d$.
The powers-of-two controls attain equality. The reduction above handles
larger kernels automatically.
For superlogarithmic growth this approach would need $M\gg d^2$
at $N=2^d$.

For a sharper negative result, bound the upper tail of the nullity
of the binary evaluation matrix on the nonzeros of a random $g$.
At $M=2d+1$ its column count is exactly half the cube. At $M=2d+2$
it is less than half by half the central binomial coefficient.
To exclude every placement at a fixed $M$, a bound below $(M+1)^{-N}$
on the probability of a second kernel vector would suffice.
The samples alone give no such tail bound.

## Reproduction

From the repository root, the four Lean files are imported by the default
build and the axiom audit. The experiments need Python 3 and a C++17
compiler. The commands regenerate the TSVs.

```sh
lake build
lake env lean Mod6WeakOR/Axioms.lean
python3 -B experiments/embedding_bounds.py
python3 -B experiments/embedding_search.py
python3 -B experiments/irregular_origin.py
python3 -B experiments/word_search.py
python3 -B experiments/adaptive_placement.py
python3 -B experiments/kernel_acid.py
```
