# Testing the 71-to-81 extension at modulus 24

**No 81-input witness survived.** The original 71-input code passes the
independent checks at degrees (7,8). The CRT shortcut is exactly equivalent
to width four for feasibility. The unrestricted width-five question at
81 remains open. The arguments below are paper proofs and finite checks,
outside Lean.

Let W be the integer codeword weight, g=W mod 3, b=g² and q=[8 ∤ W].
The target is deg q ≤7, deg b ≤8 and no common zero except the origin.
The width-five assumption gives deg g ≤5. The expressions for q and b
and the initial calibration are in the [earlier report](README.md).

## What happens to the seed

The integer Möbius identity for a five-set S is

    Σ_{∅≠U⊆S} (−1)^(5−|U|) XOR_U = 16 x_S.

It follows directly by expanding the parities. Requiring g to use only
rows of width at most four forces the multiplicity of each five-set to
be divisible by three. Indeed its top ternary monomial can only come
from that five-set. Three times the displayed identity vanishes modulo
24. Hence every group of three five-site rows can be replaced by signed
multiplicities on proper subsets. Reduce the new multiplicities modulo
24 to obtain nonnegative ones. All W residues, both degree tests and
avoidance are preserved. Avoidance itself forces injectivity. Length
need not be preserved.

The seed has one copy of each five-set. Replacing one by nine keeps the
binary residue while eliminating its ternary contribution. This creates
failures already on the original 71 sites at input weights 24,32,48,64.

Even retaining the quintic part, the entire profile (71,10) is excluded.
If g is invariant within the two blocks, it depends only on their counts
modulo nine by Lucas and deg g ≤5. Choose seven disjoint nine-sets in
the first block and one in the second. On all unions g=g(0)=0. Thus q
would have to compute OR on eight bits in degree seven, which is
impossible. No invariance of q is required here.

In fact **even adding one bit** fails if both tests stay symmetric on the
old 71 bits. With the new bit fixed to zero, the two tests depend on old
weight modulo eight and nine respectively. By CRT the 72 old counts
0 through 71 realize all pairs of residues. Since both tests are Boolean,
each must be exactly the indicator of a nonzero residue. Their top
coefficients at degrees seven and eight are nonzero, as seen by
restriction to seven and eight bits respectively, where each is OR.
Changing the new bit to one changes each polynomial by a polynomial of
strictly lower degree on the old bits. Both top coefficients survive.
The two new slices are therefore nonconstant Boolean functions of the
same respective residues. Choose a zero of each and use CRT again to
get a forbidden input with the new bit one.

## Two broader exclusions at 81 inputs

Call a class exchangeable for a given function if arbitrary permutations
within it preserve that function. **Neither W modulo eight nor W modulo
three can have a partition into ten or fewer exchangeable classes.**
The partitions need not be the same. The hypotheses concern the residues
themselves, and can be checked on a row multiset modulo the corresponding
divisor. These arguments do not exclude arbitrary nonsymmetric matrices.

### Binary residue

If there are at most ten classes, at most nine have odd size, since the
total is odd. Choose 36 disjoint pairs within classes and set all other
bits to zero. Tie each pair to one bit. The binary residue before tying
has a count expansion in products of binomials in the class counts.
Coefficients of total order j are multiples of 2^(j−1) by the XOR
identity and uniqueness of multilinear coefficients modulo eight.
Only orders 1,2,3 can contribute. At class counts 2t_i every mixed
term vanishes modulo eight, as do the within-class cubic terms since
C(2t,3) is even. Also 2 C(2t,2) equals 2t modulo eight.

Consequently W on the paired cube equals 2L modulo eight, where L is
an integer weighted sum of the 36 bits. Its coefficients can be taken
in {0,1,2,3}, so L is a weight of repeated singletons. The restriction
of 1−b has degree at most eight, equals one at zero and vanishes at
every nonzero point with 4 | L. The [mod-four separator bound](bounds.md)
forces at most 4·8+3=35 bits. This is a contradiction.

### Ternary residue and order-three symmetries

More generally, g cannot be invariant under a permutation consisting
of m≥21 disjoint 3-cycles and fixed points. This includes every nonzero
translation on the affine space AG(4,3). A partition into at most ten
classes supplies at least ceil((81−20)/3)=21 such cycles.

Tie the bits within each cycle to one bit y_i, leaving fixed bits z.
In the ternary multilinear expansion all monomial orbits of size three
cancel. Invariant monomials contain whole cycles, and degree five allows
at most one whole cycle. Therefore

    g(y,z) = g₀(z) + Σ_i α_i(z) y_i,     deg α_i ≤2.

We construct eight independent disjoint choices on which g vanishes
identically, again contradicting the binary degree. Any three scalars
in F₃ have a nonempty zero-sum subset. For m≥24 use eight disjoint
triples of coefficients at z=0 and choose one such subset in each.

For 21≤m≤23 start with the coefficients α_i(0). Repeatedly remove a
singleton zero or two opposite nonzero scalars, saving each as a group.
If we reach 24−m groups, the remaining coefficients already give enough
further disjoint zero sums by taking triples. Indeed with r=24−m
the total is at least r+floor((m−2r)/3)=8.

Otherwise there are r≤23−m saved groups and all remaining coefficients
are the same nonzero scalar. Put L=7−r. At least 3L coefficients remain.
We seek a nonempty z with the following properties.

* g₀(z)=0.
* The sum of the α_i(z) on each saved group is zero.
* If fewer than 3L+2 coefficients remain, fix 3L of them in advance
  and also require their total at z to be zero.

All these equations hold at zero. Their simultaneous zero indicator
has degree at most eight for the first factor (restrict 1−b), plus at
most four per additional factor by squaring each sum. For m=21,22,23
there are at most 2,1,0 additional factors respectively. The bounds
16,12,8 are strictly below the numbers 18,15,12 of fixed bits. Thus
the indicator cannot be a delta, proving existence of the desired z.

Among any five scalars in F₃ there is a zero-sum triple, either three
equal or three distinct. With at least 3L+2 remaining coefficients at z,
greedily take L triples. With a prescribed zero-total list of length 3L,
take L−1 triples and use the last three together. At z=0 each triple
also sums to zero because its three coefficients agree. We have seven
groups working at both 0 and z. The support of z is the eighth disjoint
choice. This proves the claim.

## Finite geometry and repairs

[The runner](lift81.py) uses two methods to break symmetry. Each repair
switch adds a row multiset. For a forbidden input x the weight is affine
in the switch bits modulo 24. A bitset indexed by all switch assignments
is partitioned by this residue and the zero part is removed. Every
eliminated setting therefore has an explicit counterexample. The
independent gate is run on every proposed matrix. The other settings
are rejected in batches by those counterexamples.

* For (71,10) start with the 71-site seed and ten singletons. Mixed
  orbits with i old and j new sites receive copies in multiples of
  three or eight. Compensating old-only rows preserve W modulo 24
  when the ten new bits are zero. The ternary changes have degree at
  most three, so the cross term with the seed has degree at most eight.
  All 32,768 settings of 15 switches were excluded in 42 rounds.
* Write AG(4,3) as nine affine planes indexed by their first two
  coordinates. The other two coordinates specify lines in each plane.
  A pair of nonparallel lines has a five-site union. The marked family
  uses such unions, individual lines, a marked singleton and four-site
  symmetric differences, leaving one site per plane outside the local
  corrections. The covered family uses a parallel class, two crossing
  lines and a five-site union. Each of its four local choices per plane
  passes every one of the 511 nonempty single-plane tests.
* Each family was run with two global tuples. The split tuple (1,1,1,1,3)
  has no quintic ternary contribution. The quintic tuple (1,1,1,3,1)
  has a symmetric ternary square of degree eight, with subsequent
  ternary edits of degree at most three. There are two switches per
  plane. All four runs excluded all 262,144 settings apiece. No optimal
  defect over the excluded settings is claimed.

### Exhaustion beyond the marked switches

[anchored.cpp](anchored.cpp) excludes every weight of the form

    F(|x|) + Σ_{i=1}^9 h_i(x_i)  modulo 24,

where F is the weight of complete symmetric orbits of width at most
five, x_i are disjoint eight-site groups, and the other nine sites
enter only through F. Each h_i vanishes at zero and has linear parity,
with no further restriction. This covers arbitrary local row multisets
on the eight sites. It does not cover the all-site variant.

The global binary residue has 8·4·2 choices of binomial coefficients
with the divisibilities above, and the ternary side has 3^5 choices.
Discard signatures failing on the nine free sites and identify unit
scalings modulo 24. There are 1,078 signatures left. At total occupied
local size t>0 the sum of offsets must avoid all −F(t+j) for 0≤j≤9.

Choose just one local configuration of each size 1 through 8 per group.
For sizes 2,4,6 we can require even offset, since among eight binary
parity coefficients there are at least three disjoint equal pairs.
The program first sorts the nine size-eight offsets, checking every
subset by a cardinality-indexed residue DP. It then fills the smaller
sizes with the fewest options first. For each open entry it computes
all sums using the other groups and excludes every conflicting residue.
Allowing the representative offsets to vary independently relaxes the
problem. Of 1,442 full-size multisets reaching this stage, none pass.

## Verification and reproduction

[The verifier](lift_audit.py) uses the symbolic dual projection described
in the [original report](README.md). For the two-block case it takes
products of signed Krawtchouk sums, checks against direct odd intersection
counts, computes the two actual degrees by bivariate binomial inversion
and solves an independent count-grid SAT instance.

For the planes it computes the signed local row sums by Walsh transform.
It convolves exact integer counts indexed by sign weight and local negative
row count. The global negative count depends only on sign weight. The
resulting factored dual polynomial gives every primal histogram bin by
MacWilliams substitution. A separate SAT encoding uses 81 input bits,
local truth tables and binary adders for the weight residues. The degree
upper bound uses the exact global polynomial and the degree of the local
edits. Nonzero top coefficients on a transversal certify matching lower
bounds. All proposed matrices include every singleton and therefore
have full rank. Four small controls match literal enumeration.

Run `python3 -B lift81.py` in this directory with Python 3.13, python-sat
1.9.dev27 and a C++17 compiler. The seed and lift have a combined
30-second cap, each geometry run has 60 seconds, and compilation and
the final exclusion each have 30 seconds. See [the exact output](lift81.txt).
