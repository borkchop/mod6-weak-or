# Symmetry obstructions at 64 inputs

Let q be binary of degree ≤7 and let g be ternary of degree ≤4 on the
Boolean cube, both zero at zero. Put P=1−g² over F₃. Suppose that among
the zeros of q, P is supported only at zero. For the code application
q is the test for weight nonzero modulo eight and g is weight modulo
three. All degrees below are Boolean multilinear degrees unless stated
otherwise.

**Claim.** At 64 inputs neither q nor P can be symmetric. This also
excludes larger dimensions with either symmetry by fixing excess bits
to zero. Together with the 63-input construction this gives a sharp
bound even with symmetry required on just one side.

## A basis on layers

Write t for input weight and x_S for a squarefree monomial. Call
S={s₁<...<s_j} in one-based indexing ballot if s_i≥2i for all i.
On the t-layer of n bits the x_S for ballot sets of size at most
min(t,n−t) form a basis over any field.

Here is an induction proof. The assertion is immediate for t=0.
For t≤n/2 split by the last bit. Sets avoiding that bit give the
basis on the t-layer of n−1 bits. When n=2t there is no ballot set of
size t avoiding n, exactly as required. Sets using the last bit vanish
on the first part and give the basis on the (t−1)-layer after dropping
that bit. This proves the claim by a triangular matrix. For t>n/2,
complement all bits. Products of (1−x_i) expand triangularly on ballot
sets since all subsets of a ballot set are ballot.

For degree d≤n/2 this gives a polynomial basis

    x_S C(t−j,k),     j=|S|,  S ballot,  0≤k≤d−j.

Interpret each entry as the sum of monomials on (j+k)-sets containing
S. At each homogeneous degree its coefficient matrix is exactly the layer
basis just proved. On a layer with t≥j the coefficient multiplying x_S
is a binomial polynomial p_S(t) of order ≤d−j. Binomial polynomials of
order <9 over F₃ or <8 over F₂ are periodic modulo 9 or 8 respectively,
by Lucas' theorem. Consecutive residues of length h+1 determine an
order-h polynomial by Pascal differences, also in reverse order.
Shifting the binomial argument by j does not change this property.

## Symmetric binary test forces an exact ternary square

If q is symmetric, it vanishes on all multiples of eight, by periodicity
and q(0)=0. Thus P=0 on layers 8,16,...,64 and P(0)=1. Expand P in the
basis above with d=8. On layers 8 through 56 in this list every ballot
term is visible. These seven layers are consecutive residues in reverse
order modulo nine. Every coefficient with j≥2 therefore vanishes
identically. For j=1 the order is at most seven. The only possible
values are on residues 0,1, and they sum to zero since
Σ_{u=0}^8 C(u,k)=C(9,k+1)=0 in F₃ for k≤7.

Let D_r be the indicator of t=r modulo nine. The singleton terms are
(D_0−D_1)L(x) for a linear form L. The empty-set term is 1 at residue
zero, zero at residues 2 through 8 and L(1,...,1) at residue 1 by the
64-layer. Consequently

    P = D_0 + (D_0−D_1) L'(x),
    L' = L − L(1,...,1) t.

The coefficients of L' sum to zero since 64=1 in F₃. On the 9-layer
L' can take at most two values because P is Boolean. Two disjoint pairs
of unequal coefficients would give all three values by choosing one
endpoint per pair and seven fixed other points. Thus all but at most
one coefficient agree. Indeed, after removing one unequal pair all
remaining coefficients agree, and two exceptions would give two
disjoint unequal pairs. The sum condition gives L'=c(x_i−t).
On the 9-layer with x_i=1, we need 1+c in {0,1}. On the 10-layer
with x_i=0, we need c in {0,1}. Hence c=0 and P=D_0.

## No degree-four g has g² = 1−D_0

Use the ballot expansion for g on layer 9, where g vanishes. Each
coefficient polynomial vanishes at residue zero. Write r=t mod 3 and
z=C(t,3) mod 3. By Lucas, coefficients through order four are spanned
by 1,r,C(r,2),z,rz. In particular the j=4 terms vanish, j=3 terms are
scalar multiples of r, j=2 terms depend only on r, and j=1 terms have
a constant coefficient of z. Therefore

    g = z(c + d r + L(x)) + r U(x) + B_r(x),

where L is homogeneous linear, U is homogeneous cubic, and each B_r
has degree ≤2 with B_0=0. The shift t−j in the basis causes no extra
terms, by the binomial translation identity.

On layer 3 the affine function c+L is nowhere zero. The same two-pair
argument, now with one fixed other point, makes all coefficients of L
equal except possibly one. Fix that exceptional bit to zero (or any
bit if none). Absorb the common coefficient into d. Then c≠0 by layer
3. On each residue r=1,2 the polynomial

    g_r = (c+d r)e_3 + r U + B_r

squares to 1 there. Here e_j is the elementary symmetric polynomial on
the remaining 63 bits. Thus (1−(e_1−r)²)(g_r²−1) is identically zero
on the full cube.

Take the homogeneous degree-eight part. To compute this top part use
the squarefree algebra with x_i²=0, since repeated indices lower Boolean
degree. Put V=U+d e_3. The two identities give

    e_1² (c e_3 + V)² = e_1² (c e_3 − V)² = 0.

Subtract. Since 4c≠0 and e_1² e_3=20 e_5, we have e_5 V=0. This implies
e_1² V=0. To see this, expand the coefficient vector of V in the ballot
basis on triples. Multiplication by e_5 sums the triple coefficients
inside each 8-set. For ballot size j=0,1,2,3 the respective factors
are C(8−j,3−j)=56,21,6,1. Independence on the 8-layer leaves only
j=1,2. Multiplication by e_2 instead gives factors C(5−j,3−j)=6,3
on those two components, both zero. Since e_1²=2e_2 the implication
follows. The square identities now force c² e_1² e_3²=0, impossible
because e_1² e_3²=20·56 e_8 is nonzero in F₃.

## Symmetric ternary test also fails

If P is symmetric it equals one at all multiples of nine. Thus q must
be one on layers 9,18,...,63. In the binary ballot expansion of q every
nonconstant-in-the-layer term vanishes. For j=1 all seven layers are
visible, and for j≥2 at least the first six are visible. These consecutive
residues modulo eight suffice since the order is at most 7−j.
Hence q itself is symmetric and the preceding contradiction applies.
The runner checks the layer interpolation matrices in both arguments.

For the symmetric defect count at 65, q necessarily vanishes on layers
8,16,...,64. If g is symmetric it must have a second zero residue modulo
nine. Otherwise its square would be 1−D_0, already excluded on 64 bits.
Each of those eight positive layers represents one nonzero residue, and
each has at least 65 points. The 65-input near miss in the
[results](results.txt) attains this lower bound.

## A restriction on asymmetric repairs

For the two near misses in the [table](README.md), no change of the
weight function depending on at most **29** input bits at N=64, or
**15** at N=65, can yield a width-four solution. This includes inserting,
removing or replacing any number of rows confined to those bits.

Pad the set of affected bits to the stated size k. Write the new weight
as T(t)+Δ(x_A) modulo 24 where T is the symmetric near miss. At any fixed
nonempty choice of i bits inside A, the outside bits realize all total
input weights from i through i+N−k. Thus −Δ must miss all those T residues.
The runner checks the following directly from the two tuples.

* At 64, for i=8,...,12 every missed residue is divisible by three.
* At 65, the same holds for i=1,...,4, and Δ(0)=0.

Hence Δ modulo three, which has degree at most four, vanishes on the
specified layers. At 64 the five consecutive interior layers force every
coefficient in the ballot expansion to vanish. At 65 the layers through
four already determine every coefficient by ordinary multilinear
interpolation. In either case the ternary test stays symmetric, which
was proved impossible above. The argument only covers these two seeds.

## Two and three exchangeable classes

The following separate computer-assisted exclusion uses the code structure.
Assume T modulo 24 depends only on the counts t_i in at most three
blocks. In particular this holds for complete orbits of rows under
within-block permutations. The unique multilinear coefficients of T
modulo eight at degree j are multiples of 2^(j−1), by the integer
expansion of parity. Within-block symmetry makes them depend only on
the block counts in the monomial. Therefore enumerate

    T mod 8 = Σ_{1≤|α|≤3} 2^(|α|−1) c_α Π_i C(t_i, α_i),

with c_α modulo 2^(4−|α|). The result is periodic modulo eight in each
count. For the ternary part write u_i=t_i mod 3 and v_i=floor(t_i/3)
mod 3. Degree at most four and Lucas imply

    T mod 3 = f(u) + (d + L u) · v,

where f(0)=0 and L is a matrix over F₃. This follows termwise because
each high digit costs degree three. The test permits **every** f with
this constant term, even when there are three blocks and degree four
does not span all such f.

For each low-digit vector u collect the set of high-digit vectors v
attained at nonempty count vectors with T=0 modulo eight. At u=0 none
may have d·v=0. At other u their scalar products with d+Lu must miss
a color, since f(u) must shift them all away from zero. These are
necessary conditions even if the ternary and binary parameters are
allowed to vary independently.

* [blocks.cpp](blocks.cpp) tests all 65,536 binary coefficient choices
  for each two-block split at 64 and 65, with early rejection at a
  nonempty all-zero digit vector. All 32 unordered splits fail at each N.
* [three.cpp](three.cpp) first applies the two-block conditions on
  each coordinate face, recording viable pair coefficients for each
  choice of unary coefficients and constant slopes. It joins the three
  tables, tries both triple coefficients, then tests the complete grid
  using all possible columns of L. Testing u=e_i and 2e_i first prunes
  their domains. The first odd unary coefficient can be normalized to 1
  by an odd unit, and the first nonzero d_i to 1 by sign. Coefficients
  of absent binomials can be set to zero, as can d_i on a block of
  size less than three. Neither normalization changes the zero tests.
* At 64 all 341 unordered positive splits fail. There were 185,732,480
  joined cases after normalization and 36,938,976 passed u=0. No case
  passed all u. The splits (21,21,21), (1,1,61) and (1,25,37) survive
  at 63 as required. A survivor of the relaxation alone would not
  certify a code.

Restriction to 64 variables preserves block symmetry and avoidance.
Thus 63 is also the exact maximum for codes with up to three such
classes. There is no reduction here from arbitrary matrices to three
classes.
