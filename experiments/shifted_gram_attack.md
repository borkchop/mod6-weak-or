# Shifted punctured Gram matrices

**PRUNED for individual shifts.** At d=K=3 there are balanced cubics of
polar analytic rank N−O(1) for which **every** shifted Gram matrix is
singular over F3. This includes the zero shift. An explicit quadratic
weight, also a linear combination of shifts, gives full rank for the
same family. The high-rank implication for combinations remains open.

## Checked sweep

Counts are (polynomial, K) cases. The last column requires the unweighted
matrix and every single-bit shift to be singular.

| Family | Cases | Singular base | All units fail too |
|---|---:|---:|---:|
| Dense cubics | 80 | 29 | 0 |
| Tr(x^7) | 12 | 5 | 0 |
| Tr(x^13), Kasami | 12 | 5 | 0 |
| Tr(x^7+x^3) | 12 | 4 | 0 |
| Tr(x^3), Gold quadratic | 14 | 10 | 9 |
| Disjoint AND blocks, d=3,4 | 9 | 5 | 5 |
| Cyclic cubics | 40 | 27 | 10 |

Across 40 fresh dense cubics at N=14, K=3,4, 731/1120 unit shifts
worked. Two distinct units both worked with frequency 0.4315 versus
0.4260 from multiplying marginal rates. Conditional on a singular base,
237/406 units worked versus 494/714 on nonsingular bases. These are
descriptive frequencies on reused polynomials. They establish neither
independence nor a deterministic repair rule. In a transitive action
all unit ranks coincide by conjugacy.

**Balanced cyclic witness.** Seed 2000, N=20, K=3 has M=1351. The base
and all 20 unit matrices have rank 1350. Shift mask 3, the sum of base
and first shift, and the first coordinate character each give rank
1351 separately. Every nonzero direction has polar contraction rank
at least 14. The exact trilinear bias is 7387648/2^40, giving analytic
rank 17.1833 bits. All ten cyclic failures cleared with a two-bit shift.

Five of the ten cyclic failures also exclude **all affine weights**.
If such a W has a zero anywhere on the cube, 1−W² is a nonzero
polynomial of degree ≤2 killed by the weighted Gram. Otherwise W is
a signed constant or signed single character, since two nonzero linear
coefficients already attain all three values. Transitivity reduces the
character test to one site.

## Proved obstruction for all shifts

Take m ≡ 9 mod 18, m≥9. Write N=2m+7 and

    h(x,y) = x · y³,   q(x,y,z) = h(x,y) + parity(z),

where x,y are m-bit vectors, cubing uses GF(2^m), the dot product uses
binary coordinates and z has seven bits. Cubing permutes the field, so
summing over x gives every Walsh magnitude of the sign of h equal to
2^m. Hence every derivative of h in a nonzero direction is balanced.

The polar tensor has bias (7−6/2^m) / 2^(2m). Indeed, contraction by
(a,b) with b nonzero has rank 2m−2. The cross block v ↦ b²v+bv²
has one-dimensional kernel and the remaining alternating block vanishes
on that kernel. For b=0 and a nonzero the rank is m−1. In trace
coordinates its radical equation for nonzero v is A v³=1, with A the
nonzero trace dual of a. Averaging 2^(-rank) gives the formula.
The seven linear bits do not affect this tensor. This also forces growing
cubic Schmidt rank. A sum of r linear-times-quadratic terms has polar
tensor zero on the common linear kernel cubed. A first contraction in
that kernel has rank at most 2r, giving polar bias at least 2^(-3r).
The ordinary bias is zero and the largest normalized Walsh magnitude
is 2^(-m).

Index columns by active and tail frequencies (S,T), |S|+|T|≤3.
On zeros of q a shift with active part b has weight ± the derivative
sign of h in direction b. For each active assignment the allowed tail
is one parity class. Its character sum is 64 on matching tail indices
and zero otherwise since a difference of two indices has weight ≤6.
Puncturing subtracts one signed all-ones outer product.

* If b=0 the matrix is ±(2^(N−1) I − J). Both 2^(N−1) and
  M=sum_{i≤3} C(N,i) are 1 modulo three, since N ≡ 25 modulo 36.
  This gives rank M−1.
* For b nonzero the 35 singleton blocks indexed by |T|=3 vanish
  by balance before puncturing. At least 34 null dimensions remain.

At N=25 the C++ check used the exact block decomposition, M=2626.
The base rank was 2625 and the 18 active unit ranks ranged from 603
to 1721. This obstruction uses seven linear tail sites. The cyclic
example above has no radical direction.

## Proved bypass for the same family

Use the following Walsh coefficients on the first five active bits.
All omitted entries vanish.

    mask    0  1  4  5  6  8  16  18  20  24
    coeff   1  1  1  1  2  1   2   1   1   1

This weight W has degree two and W(0)=0. Write f=(-1)^q. All frequencies
of fW use every tail bit, so its Walsh transform vanishes through weight
six. Expanding the zero indicator (1+f)/2 therefore gives the weighted
Gram as half the full-cube W matrix, with no puncture term. Fixing the
outside frequency splits it into five-site compressions of radii 0..3.
Exact elimination gives ranks 1,6,16,26, all full. This proves origin
degree >3 **without assuming anything about rank(E)**.

The translate span of f over F3 consists exactly of functions supported
in Fourier space on supp(f̂), by Walsh inversion. Here that support is
all frequencies containing the seven tail bits, since h is bent. Thus
fW is a combination of translates and agrees with W on zeros.

## What remains open

The preceding sufficient condition requires W(0)=0, vanishing low
modes of fW and invertible compressed multiplication by W. It cannot
follow from high rank alone even for quadratic weights at the balanced
20-bit witness. There the system forcing those low modes to zero has
rank 211 on 211 coefficients. **The missing step for combinations**
is to control the low modes that survive, or to prove the following
equivalent finite-field condition. Take W to be a formal linear
combination of characters at frequencies where f̂ is nonzero modulo
three. Reduce the determinant polynomial in those coefficients by
t³=t. The required lemma is that some coefficient survives. This is exact since a polynomial
of individual degrees ≤2 represents the zero function on F3 precisely
when it is zero. An integer magnitude bound does not certify a nonzero
residue.

Even unrestricted diagonal feasibility is exactly full column rank
of E, by selecting independent rows. Ruling out a separator is weaker.
For the 12-site XOR of three disjoint quartic monomials, K=5, rank(E)
is 1574 of 1586 with no separator. A direct non-Gram sufficient test
is a frequency U of weight >K with f̂ zero modulo three throughout its
radius-K ball. Then the full zero indicator times χ_U has value one
at the origin and annihilates every tested column. This works in the
tail family by taking four active bits.

## Reproduce

From the repository root with assertions enabled, compile and run

    c++ -O3 -std=c++17 -pthread experiments/shifted_gram.cpp -o shifted
    ./shifted > shifted_gram.tsv 2> shifted_gram_checks.txt

The TSV uses d and d+1 subject to M≤5000. Each unit rank list is
in bit order. A dash skips a nonsingular structured base. All 2038
listed unit tests check the Fourier identity in integers at every
frequency. The joint failures additionally test two-bit shifts
(pair_mask), base plus c times unit j (mix_code=2j+c, c=1 or 2),
and χ_j (unit_character). Each search stops at its first success,
with −1 for no success or untested. mix_rank is the last rank tried.
Walsh magnitudes are unnormalized. polar_bits is exact for cyclic and
Gold cases, otherwise a 1024-contraction estimate. The checks file
records exact cyclic histograms and the separate 25-site calculation.
