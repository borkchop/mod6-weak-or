# No quadratic extension of the 27-site pair

On the y=1 slice write Q = e1+e2+e3+B and F = e2+2e3+C,
where B,C are arbitrary quadratics in their respective fields.
Suppose F=0 implies Q=1. Put P=1-F² over F3. Every squarefree
degree-six coefficient of P is the same nonzero scalar, since
C(6,3)=20. This remains true after fixing coordinates. Boolean
multilinear degree equals maximum Walsh weight over F3, using
characters (-1)^(u.x). The top-degree coefficients change by a
common nonzero factor. Run extension27.cpp for the finite checks.
This is a mathematical proof with C++ checks, outside Lean.

## Equal weights at distance at most eight

Fix two equal-weight settings of at most eight sites. On the remaining
n >= 19 bits let A be the binary difference of Q, and L the ternary
difference of F. Both are affine because the symmetric parts cancel.
We show that L=0 implies A=0. Write T for the support of the linear
part of A and t for its size. Use P from the first setting.

H=P(1-L²) is supported on A=0, so translation by T preserves its
Walsh support. Its degree is at most eight. For any 8-set U with
|U intersect T| < t/2 the coefficient must vanish, since toggling T
increases its weight. Up to a nonzero scalar the coefficient is e2 of
the eight linear coefficients of L. On any ten sites where all such
8-set coefficients vanish, at most one coefficient of L is nonzero
(check by counting pluses and minuses). If A is constant one, H=0
and the same test applies everywhere. Constant zero needs no proof.

* For 1 <= t <= 12 any two outside sites fit into ten sites using
  at most floor((t-1)/2) from T. Thus at most one outside site occurs
  in L. If A=1,L=0 were possible, at least six outside sites would
  remain free, contradicting the degree-six coefficient of P.
* For 13 <= t <= 16 **any** two sites fit into such a ten-set.
  For t>16 we have H=0. Hence L uses at most one variable in both
  cases. Fix it to achieve L=0 if possible. Then P is supported on
  A=0. A remaining parity of size >12 is impossible by the same
  Walsh translation argument at degree six. If just 12 remain,
  at least six sites outside that parity are free on A=1.
  For constant A=1 the same free-site argument applies.

## Five swaps

Take five disjoint pairs, choosing one endpoint per pair, fixing
all other bits. Q and F restrict to quadratics on the five choices.
Equal F values give equal Q values except possibly at antipodes.
If a color splits, it occurs at exactly two antipodes. A nonconstant
binary quadratic and its complement each have support at least eight
(fix the other bits and use a top monomial). Each binary value must
therefore occur on a nonsplit color since three split colors could
supply at most three points of that value. The two remaining colors
both occur, are nonsplit, and have opposite values. Flip choices and normalize colors to put the split at
0 and 31 with F=0 and F(1)=1. The 14 other singleton and pair values
are signs. Of 16384 tables, 57 have precisely the required zero set,
and neither assignment to the antipodes ever gives a binary quadratic.

Therefore Q is a function of F on every five-pair cube. Its sign is a
ternary polynomial of degree <=4 there, by interpolation on three
colors. The alternating sum is zero modulo three. For the sign of a
binary quadratic each unnormalized Walsh coefficient is zero or a
signed power of two, so this sum vanishes over the integers too.

We use the elementary Walsh fact throughout. A quadratic sign in m
bits has Fourier support a coset of the image of its polar form, of
dimension its binary rank r, and unnormalized magnitudes 2^(m-r/2)
there. Squaring the sum and summing first over the base point leaves
only translations in the radical. On that radical the phase is linear,
giving exactly this coset and magnitude.

## One parity has small polar rank

Work initially on the even slice. Choose the largest t for which a
t-pair alternating sum h(z) of the sign of Q can be nonzero, where
z consists of the remaining 27-2t bits of prescribed parity.
Then 0 <= t <= 4 by the five-pair result (higher differences factor
through it). The function h is symmetric in z since any further
swap difference vanishes.

In orientation bits s and free parity coordinates z, Q is quadratic
because on the even slice it equals B+e2. Summing its sign against
the all-ones character in s gives a function h supported on an
affine space of codimension at most t in the z slice, by the Walsh
fact applied in s with linear term depending affinely on z.
This support is permutation invariant and has more than two points.
The orbit of any vector with both bit values
affinely spans its entire parity slice by taking swap differences.
Thus h is nowhere zero. Its magnitude is fixed and its sign is
quadratic in z. Indeed the varying linear term differs from a fixed
one by an element of the polar image, so an affine shift of s
completes the square using a linear right inverse on that image.

A symmetric quadratic on a parity slice is constant or e2 plus a
constant. Eliminate the last bit and use symmetry in the remaining
bits. Their e1 equals e2 on the full slice plus their own e2,
up to a constant (substitute the prescribed parity).
On the paired restriction e2 depends on z as e2(z) plus a constant.
Hence, for R=Q or Q+e2 on the even slice, the corresponding alternating
sum is a nonzero constant. The Walsh support of the sign of R on the
paired restriction intersects the fiber of orientation frequency
all-ones in exactly one point, so its dimension is <=t. The paired
restriction has codimension t in the even slice. Restoring t rows
and columns increases polar rank by at most 2t. The rank is <=12.

On the odd slice Q=1+B. Consequently the polar forms on the two
parities differ by that of e2 on the even translation space. Thus
on **one** parity the actual Q has rank <=12.

## Small rank forces Q=1 on that parity

On this parity the sign spectrum is an affine space with direction D
of dimension <=12 in the 26-dimensional frequency space (masks modulo
complement). Every frequency has a representative of weight <=4.
Otherwise take a frequency with at least five sites on each side.
Greedily select five disjoint crossing pairs whose masks are independent
modulo D. After i<5 choices, remaining crossing pairs span the even
masks on 27-2i sites, dimension 26-2i, since their graph is connected.
This dimension survives quotienting by complement since 27 is odd,
and exceeds 12+i. The selection is therefore possible.

Apply the five commuting identity-minus-swap operators to the sign.
The chosen Fourier coefficient survives unchanged because all other
terms would require a shift by a nonempty sum of the pair masks in D.
But the result is zero by the five-swap argument, a contradiction.

The unique low-weight representatives form an actual affine space
in 27 bits. Any four summing to zero modulo complement cannot sum to
the all-ones mask since their total weight is <=16. Average weight
is <=4, so at most eight coordinates occur (each used at least half
the time). Thus Q on this parity depends on at most eight sites.
If it ever equals zero, fix those sites. P would vanish on a parity
of at least 19 free bits, impossible by Walsh translation at degree six
and its nonzero top coefficients.

## Final contradiction

On the other parity Q now equals e2 plus an affine function, as its
polar form is that of e2. Complementing some variables absorbs any
linear term on a parity slice, by the polarization formula for e2.
Thus Q vanishes on a full progression of weights r modulo four in
the transformed coordinates. P must vanish there too, while its
degree-six coefficients stay nonzero up to signs.

Restriction to that progression is injective in ternary degree <=6.
The difference between the 10 and 01 restrictions lowers degree by
one and shifts the layers by one. Induct from constants to conclude
that all differences vanish and hence the polynomial is symmetric.
At depth j the symmetric evaluation matrix has columns C(w,i) for
0 <= i <= 6-j and rows 0 <= w <= 27-2j with w+j = r modulo four.
All 28 matrices have full column rank over F3. This contradicts P.
