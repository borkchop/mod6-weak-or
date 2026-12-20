# Local binary codes for Theorem A

**The width-four search reached 63 inputs at modulus 24.** The target of
65 remains open for unrestricted row patterns. Every such solution would
need length at least 103, and neither of its two vanishing tests could be
symmetric. Even three exchangeable input classes are impossible at 64.

At modulus 12 and width at most three, **the unrestricted maximum is 27**.
See [the proofs](bounds.md) for this sharp bound, the length obstruction
and the general upper bound of 140 at modulus 24. These are mathematical
arguments outside Lean. [One-sided symmetry](symmetry.md) gives the sharp
63 bound when just one test is symmetric.

The starting point was [Theorem A](../../Mod6WeakOR/CodeWeight.lean),
[the local polynomial formulation](../../Mod6WeakOR/CutWeakOR.lean)
and [the previous caps](../dec19_w_local_caps.md). The last note already
records 27 and 55 for width three, with upper bounds of 48 at (12,3)
and 263 at (24,4). Code coordinates called columns there are rows here.

A separate local branch, commit `adc195b` in
`experiments/dec19_codex_w3_w4_scaling.md`, already reports the
three-block maximum 63. The independent search below reproduces that
maximum and reduces the symmetric length at 63 from 641,235 for
(0,3,1,1) to 637,581. The one-sided symmetry proof allows the other
test to have arbitrarily many classes.

See also the [71-to-81 extension and finite-geometry exclusions](lift81.md).

## How to reconstruct every matrix

The two calibration matrices contain all singletons once. Partition the
inputs into two blocks and include each unordered pair **within** a block
once. There are no crossing pairs. At counts i and j in blocks of sizes
a and b the weight is i(a+1−i)+j(b+1−j).

| M | N | a,b | width | s | r | rank | forbidden nonzero words |
|---:|---:|---:|---:|---:|---:|---:|---:|
|12|13|5,8|2|51|38|13|0|
|24|25|5,20|2|225|200|25|0|

For every other matrix below, the j-th entry of the tuple gives the
number of copies of **every j-subset** as a row, starting at j=1.
The exact checks give rank N and zero forbidden nonzero words in every
row of the table. The length is the sum of the multiplicities times
the corresponding binomial coefficients.

| M | N | multiplicities | s | r = s−N |
|---:|---:|:---|---:|---:|
|12|27|(0,1,1)|3,276|3,249|
|24|37|(3,1,1)|8,547|8,510|
|24|49|(3,1,1)|19,747|19,698|
|24|55|(0,1,1)|27,720|27,665|
|24|63|(4,1,1,1)|637,581|637,518|
|24|65|(1,1,1,1,1)|8,982,753|8,982,688|
|24|71|(3,1,1,1,1)|14,051,397|14,051,326|
|48|65|(38,0,1)|46,150|46,085|
|48|127|(4,1,1,1)|10,676,509|10,676,382|

[The length search](search.cpp) minimizes s, equivalently r, within the
two-block width-two family for the calibrations and within the fully
symmetric family at each requested width for the rest. Higher multiplicities
can be reduced modulo M without changing avoidance. A zero image of a
nonzero input would itself violate avoidance. Thus reduction cannot destroy
injectivity of a solution. Costs are nonnegative, so pruning at the incumbent
length is safe. The tables give no claim of minimum length over arbitrary G.

## The polynomial pair

Write T(x)=|Gx| and let e_j denote the elementary symmetric function.
For M=24 use

    q = 1 − (1−e_1(Gx))(1−e_2(Gx))(1−e_4(Gx))    over F₂
    b = T(x)²                                      over F₃.

The three e values are the low binary digits of T by Lucas' theorem.
Thus q vanishes exactly on 8 | T and has degree at most 7, since each
row parity is linear over F₂. A parity on S expands over the integers as
the sum of (−2)^(|J|−1) x_J over nonempty J contained in S. Therefore b
has degree at most 2w and vanishes exactly on 3 | T. Both vanish at
zero, and the two tests together isolate zero. In the separator convention
of CodeWeight.lean the ternary function is 1−b. For M=12 or 48 replace
the binary divisor by 4 or 16, giving binary degree bounds 3 or 15.

For a short hand check on the 63-input code, the weight residues in
increasing order of input weight residue, starting at zero, are

    mod 8    0 1 2 7 4 5 6 3
    mod 3    0 0 2 1 2 2 2 1 2    (input weight mod 9).

The periods follow from the binomial expansion above. The first positive
multiple of 8 that is 0 or 1 modulo 9 is 64.

**The width-five relaxation has actual degrees (7,8)** at both 65 and 71.
Its binary test is input weight nonzero modulo 8. Its ternary square is
input weight nonzero modulo 9. Every symmetric mod-9-periodic ternary
function is a linear combination of e_0 through e_8 by triangular
interpolation and Lucas' theorem. The runner also recovers both degrees by
Boolean Möbius inversion. This recovers the usual symmetric period pair
with period 72. It does not meet the width-four condition. Likewise M=48
changes the binary degree budget. Surpassing 64 at one degree is a finite
benchmark and would not by itself disprove an asymptotic O(d²) bound.

## Exact verification

Let A and B be the primal and dual homogeneous weight enumerators,
respectively. In all cases A(X,Y)=2^(−r) B(X+Y,X−Y).

* [dual.cpp](dual.cpp) reduces the input rows while retaining the binary
  dependencies. These form a basis for the kernel of Gᵀ. It checks width
  and full rank before enumerating all dual words by a parallel Gray walk
  for s≤128 and r≤28. [verify.py](verify.py) applies the Krawtchouk
  recurrence using Python integers, checking exact division. Enumeration
  uses a constant number of machine words here. The transform costs O(s²)
  integer operations. [brute.cpp](brute.cpp) independently enumerates
  the primal code and agrees on all bins of 33 small tests.
* For a calibration block the matrix is a rooted complete graph cut map.
  The dual consists of even subgraphs. An integer dynamic program removes
  one vertex at a time, tracking the number of odd remaining syndromes
  and the number of selected edges. Multiply the two dual polynomials
  and transform. The results agree with cut counts and with literal
  enumeration of all 8,192 and 33,554,432 inputs.
* For complete row orbits the large dual is represented **symbolically**.
  Project a subset of rows onto zero syndrome by averaging over all signs
  on the N checks. A sign assignment with h negatives contributes one
  factor X+Y per positive row product and X−Y per negative row product.
  The signed sum over size-j rows is the coefficient K_j(h) of z^j in
  (1+z)^(N−h)(1−z)^h. With multiplicities m_j put
  q_h=(s−Σ m_j K_j(h))/2. Thus

      2^N B(X,Y) = Σ_h C(N,h) (X+Y)^(s−q_h) (X−Y)^q_h.

  MacWilliams substitution turns each term into 2^s X^(s−q_h) Y^q_h.
  This is exact character projection, algebraically equivalent to grouping
  primal messages by weight. It does not enumerate 2^r individual dual
  vectors. Small controls expand the ordinary dual polynomial coefficient
  by coefficient and check the transform against brute force. Rank is
  verified separately by binary elimination on a spanning subset of
  actual rows. Each entire orbit has known width.
* [sat_orbits.py](sat_orbits.py) uses the integer parity expansion
  independently of the signed-row recurrence. It joins two half-input
  counts by Vandermonde convolution and checks the entire histogram.
  The SAT instance encodes one count per half and the resulting residue,
  excludes the empty input and requires residue zero. This is a finite
  table encoding. Its completeness relies on the stated exchangeability.
  Both calibrations also pass the SAT test. General asymmetric high-rank
  searches are not certified by this encoding.

## What failed at 65

The [two-class](blocks.cpp) and [three-class](three.cpp) checks use
independent binary and ternary constraints. [Their derivation](symmetry.md)
explains why the relaxation is sound for exclusions. The closest symmetric
failures have exactly one forbidden input at 64 and 65 at 65, all on the
weight-64 layer. The matrices (3,1,0,1) at N=64 and (5,1,2,1) at N=65
have A_192=1 and A_125376=65 respectively, and no other positive forbidden
weight. These defects are minimal by the forced layers in the symmetry proof.

[explore.py](explore.py) tests cyclic shifts, partial circulants,
block-diagonal rows and bridges. Five rounds of annealing retain sampled
violations as counterexamples, replacing rows or exchanging two columns
on a subset of rows. A literal global permutation would preserve the
enumerator. These are bounded heuristic probes. The final histograms are
exact. At N=65, r=28, the annealed matrix still has
2,740,699,513,074,852,650 forbidden nonzero words, including
310,164,969,822,588 of weight 24. A genuine order-five quasi-cyclic
example has A_24=182,722,252,824,980 at r=25. For the double circulant
of length 130 a prefix of 16 input ones produces weight 24.
The length bound in [bounds.md](bounds.md) covers every r≤37 regardless
of how well these probes perform.

## Reproduction

Use a POSIX host, Python 3.13 with python-sat, and a C++17 compiler
supporting 128-bit integers. The run here used Apple clang with -O3.
From this directory run

    python3 -B reproduce.py

The runner builds in a temporary directory. It allows 25 seconds for
each calibration, 30 seconds per ladder rung, 20 seconds per boundary
or relaxation, 30 seconds for the two-block and numerical checks and
180 seconds for all three-block partitions. A timeout fails the run.
The [recorded output](results.txt) includes the negative trials.
