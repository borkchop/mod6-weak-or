# Support ranks and high analytic rank

## Checked on 27 minimum-degree separators

Each cell below gives the minimum ternary degree, the support size including
zero, the ternary rank of A and the binary rank of B, in that order.
Here \(I=P^2\), \(A_{xy}=I(x+y)\), and \(B_{xy}=1-q(x+y)\).
The same Boolean table I is used in either field.

| N | Trace cubic | Random cubic | Random quartic |
|---:|---:|---:|---:|
| 7 | 3, 61, 89, 16 | 3, 38, 91, 16 | 4, 23, 82, 34 |
| 8 | 4, 60, 177, 18 | 4, 64, 166, 18 | 4, 69, 168, 44 |
| 9 | 5, 82, 347, 20 | 5, 79, 350, 20 | 4, 183, 333, 54 |
| 10 | 5, 246, 690, 22 | 5, 255, 663, 22 | 5, 258, 654, 66 |
| 11 | 5, 683, 1390, 24 | 5, 675, 1389, 24 | 6, 387, 1353, 78 |
| 12 | 6, 1091, 2759, 26 | 6, 1093, 2668, 26 | 6, 1086, 2712, 90 |
| 13 | 6, 2721, 5460, 28 | 7, 1600, 5513, 28 | 7, 1607, 5521, 104 |
| 14 | 7, 4277, 10994, 30 | 7, 4357, 10960, 30 | 7, 4322, 10931, 120 |
| 15 | 7, 11006, 21859, 32 | 8, 6602, 21808, 32 | 7, 11008, 21866, 136 |

* All 27 top forms have first contraction map of rank N. Full first
  contraction rank alone says little about the fraction of vanishing
  contractions after all but one slot are fixed. The accompanying TSV
  gives both measurements for every instance.
* The minimum K was \(\lfloor N/2\rfloor\) in 20 runs and one higher in
  seven. In 22 runs \(\deg_3 I=\min(2K,N)\), in five it was one lower.
  The generic bound \(\sum_{j\le 2K}\binom Nj\) already equals the full
  dimension in 19 runs.
* In 15 runs the support was odd and \(\deg_2 I=N\). In 12 it was even
  and \(\deg_2 I=N-1\). The binary ranks of A are respectively \(2^N\)
  and \(2^{N-1}\), by the rank lemmas below. Its ternary rank was between
  \(654/1024\) and \(91/128\) of the dimension. For all 18 cubics,
  \(\operatorname{rank}_2 B=2N+2\).
* The sampled supports span the whole space and have zero-dimensional
  translation stabilizer. They used between \(78/252\) and \(60/64\) of
  the ones of q. They hit no nonzero zero of q. As one example, at N=15
  the random cubic separator has counts by weight
  `1,1,0,0,0,0,0,1137,2085,1674,1037,457,168,36,6,0`.
  The corresponding counts of q-ones are
  `0,7,48,222,708,1469,2480,3220,3200,2529,1536,662,228,51,8,0`.
  These are properties of the chosen optimal solution. Interpolation
  prioritizes high-weight variables as pivots and activates a free unit
  column when possible, so gaps at low weights can reflect that choice.

### Checked by binary interpolation on the actual support

Let S be the computed support including zero. Restrict the binary evaluation
matrix through degree d to S, retaining the constant column. Its kernel
parametrizes all changes to q that leave its values on S fixed. The
dimension of the projection of this kernel to degree d is the difference
of the degree-d and degree-(d-1) nullities.

* For **16 of the 27** supports the kernel is zero. This includes every
  cubic at N from 10 through 15 and every quartic at N from 12 through
  15. The values on S force every coefficient of q in these cases.
* In **25 of the 27** cases the minimum binary degree isolating zero on
  S is d. Only the random quartics at N=7 and N=8 admit smaller degrees,
  respectively 2 and 3. The TSV fields `binary_origin_degree`,
  `nullity_d` and `free_top` report the three exact measurements.
* In particular these 16 examples cannot gain rank from invisible
  binary changes at degree d. This does not establish uniqueness on
  alternative supports for the same q.

### How to reproduce

```sh
mkdir -p .lake/work
c++ -std=c++17 -O3 experiments/origin_interpolate.cpp -o .lake/work/origin_interpolate
c++ -std=c++17 -O3 experiments/quartic_radicals.cpp -o .lake/work/quartic_radicals
python3 -B experiments/support_forensics.py > .lake/work/support_forensics.tsv
cmp experiments/support_forensics.tsv .lake/work/support_forensics.tsv
python3 -B experiments/analytic_padding.py
```

The TSV records the primitive modulus or random seed and trial, the exact
numerator and denominator for analytic bias, the ranks, support and hot
counts by weight, the binary ANF and ternary spectral weight profiles,
and every ternary value of P in ascending bit-mask order. The last column
recovers the entire support. The existing solver supplies both a
degree-K separator and a complementary degree-\(N-K\) polynomial. The
Python checker verifies the latter gives a dual with every moment of
degree below K zero. This certifies minimality separately from all rank
measurements.

For a binary function the integer Walsh sums modulo two are identical
at all frequencies, since both signs reduce to one. We give that parity,
the 2-adic orders of nonzero integer sums, and the count of zero sums.
This calculation uses no real-valued correlation estimate. Over
\(\mathbb F_3\) the character matrix is invertible. The number of
nonzero transformed entries equals the rank of A and the codimension
of their binary span is the period dimension of I. For B over
\(\mathbb F_2\) we eliminate the ANF vectors of all mixed first-coordinate
differences, including the empty difference. They span exactly the
translates since both operations expand in terms of one another. Both
binary rank calculations are cross-checked by direct matrix elimination
through N=9.

Analytic rank means \(-\log_2\Pr[T_q(a_1,\ldots,a_{d-1},-)=0]\), where
\(T_q\) is the top additive derivative. We contract all but two slots,
then count the radical of the remaining alternating matrix over
\(\mathbb F_2\). For quartics each independent plane contributes six
ordered pairs and the \(3\cdot2^N-2\) dependent pairs each contribute
the full radical. The C++ enumerator processes the unique representatives
\(0<a<b<a\mathbin{\mathrm{xor}}b\) with incremental binary updates.
Python recomputes these sums independently through N=9. Only the
displayed logarithms are rounded.

## Proved in Lean

### A binary lower bound

[BinaryIndicatorRank.lean](../Mod6WeakOR/BinaryIndicatorRank.lean) proves
`degree_obstruction`, `indicator_rank` and `rank_even`.
If \(P(0)\ne0\), \(q(0)=0\) and \(I(1+q)=\delta_0\) as binary functions, then
\[
   \deg_2 I\ge N-d,\qquad \operatorname{rank}_2 A\ge 2^{N-d}.
\]
The degree claim follows from the binary product rule and parity on
the full domain. For rank, let \(V_f\) be the binary translation span of f.
For any direction a, the image of the difference operator on \(V_f\)
is \(V_{\Delta_a f}\). It also lies in the kernel, since the operator
squares to zero. This proves \(2\dim V_{\Delta_a f}\le\dim V_f\), hence
\(\dim V_f\ge 2^{\deg_2 f}\) for nonzero f. If f has even support, its
binary convolution matrix squares to zero by pairing the off-diagonal
summands, giving the additional upper bound \(2^{N-1}\) for N positive.

### The high-rank counterexample

[AnalyticPadding.lean](../Mod6WeakOR/AnalyticPadding.lean) proves
`completion_mass`, `analytic_padding`, `mass_eq_radical`, `high_rank_support` and `example_863`.

Fix any normalized binary seed \(q_0\) of degree at most d with a
ternary separator \(P_0\) of degree at most k. Pick any s positions H.
Use
\[
  P=P_0\prod_{i\in H}(1-x_i).
\]
It costs at most \(k+s\). Every degree-d-or-lower binary completion f
agreeing with \(q_0\) whenever \(x_H=0\) has this same separator.

Choose a uniformly random direction matrix \(A:\mathbb F_2^d\to
\mathbb F_2^N\). For fixed A consider the phase
\((-1)^{\sum_v f(Av)}\). If A is injective and its rows on H are not all
zero, take \(i\in H\) and j with \(A_{ij}=1\), and take a linear left
inverse L of A. The function
\[
   g(x)=x_i\prod_{\ell\ne j}(1+(Lx)_\ell)
\]
has binary degree at most d, vanishes whenever \(x_H=0\), and satisfies
\(g(Av)=[v=e_j]\). Thus \(f\mapsto f+g\) pairs all completions with
opposite phases for this A.

The fraction of singular A is at most \((2^d-1)2^{-N}\), by a union bound
over possible nonzero kernel elements. The probability of zero H rows is
\(2^{-sd}\). Averaging gives a completion with
\[
  \Pr[T_f(a_1,\ldots,a_{d-1},-)=0]
   \le (2^d-1)2^{-N}+2^{-sd}.
\]
The identity of this probability with the normalized signed phase sum
is part of the Lean proof. Thus \(sd\ge N\) gives analytic rank at least
\(N-d\). When \(d<N\) it also forces exact binary degree d. This is
an existence proof. It does not compute the coefficients of the large
completion.

For the period seed take \(m=2^t,\ p=3^u,\ u\le t,\ N=mp-1\).
Use \(q_0=[m\nmid |x|]\) and \(P_0=[p\mid |x|]\), of degrees at most
\(m-1,p-1\) respectively by the existing digit polynomials in
CoupledEquiv. Their two divisibility conditions meet only at the origin.
The proof only uses the fixed period pair to supply a seed.

For \(m=32,p=27,s=20\), the common degree budget is \(d=46\) and
\(sd=920\ge863=N\). Lean verifies a normalized binary polynomial of
exact degree 46 and analytic rank at least 817 with an isolating ternary
polynomial of degree at most 46.

## Deductions and independent checks

The displayed construction actually has \(P^2=P\) and exact ternary
degree \(s+p-1\) if there are at least \(p-1\) unpinned positions.
On H together with any \(p-1\) further coordinates the coefficient on
the whole set is \((-1)^{s+p-1}\), since only the empty subset contributes.
This concerns the degree of the constructed P. It makes no minimality
claim about the large instance.

Let \(D_j=\sum_{i=0}^j\binom Ni\). Each translated column of a
degree-j polynomial belongs to the span of those \(D_j\) monomials over
its field. Although \(A\circ B=\mathrm{Id}\), their ranks over different
fields need not have product at least \(2^N\). In the example,
\[
  \operatorname{rank}_2 A\ge 2^{817},\quad
  \operatorname{rank}_3 A\,\operatorname{rank}_2 B
     \le D_{46}^2 < 2^{511},\quad D_{92}D_{46}<2^{674}.
\]
The combinatorial rank ceilings here are deductions from the constructed
pair. The integers are checked in `analytic_padding.py` and are
independent of the Lean contraction bound. The script also exhausts all
512 cubic top completions at \(N=5,s=2\) for a linear seed. The bias
histogram is \(23/128\) in 420 cases, \(11/32\) in 91 and 1 in one.
Its mean \(431/2048\) agrees with the exact fraction of exceptional
direction matrices. In this check the seed has degree below d, so
every exceptional phase is positive.

For infinitely many sizes choose \(p=3^u\), let m be the least power
of two at least p, and take \(s=m,\ d=s+p-1\). Then \(p\le m<2p\),
\(sd\ge N\) and \(d=\Theta(\sqrt N)\). This gives separators with
\(d=K=\omega(\log N)\) and top analytic rank at least \(N-d\).
The two ranks in the proposed product are each at most
\(2^{O(\sqrt N\log N)}\). Consequently even a bound of the form
\(\operatorname{rank}_3 A\ge(\operatorname{rank}_2 A)^c\) for an
absolute \(c>0\) fails in this regime.

## Open

The counterexample leaves the range \(\log N\ll d=K\ll\sqrt N\) open.
A superlogarithmic lower bound must exclude small degrees, for example
\(d=K\le(\log N)^{1+\epsilon}\) for some fixed positive \(\epsilon\).
The counterexample explains a possible next test. For a proposed
support S, minimize the top rank over all degree-at-most-d functions
agreeing with q on S. Here that minimum is zero when the seed has degree
below d. The obstruction comes from changes invisible on S. A useful
positive result would have to control this freedom or cover the
low-minimum case separately. A direct binary test is to ask whether
evaluation at zero lies in the binary span of the degree-at-most-d
evaluation rows at \(S\setminus\{0\}\), including the constant column.
Membership rules out every completion since \(1+q\) would isolate zero
on S. Proving this uniformly for small-degree ternary supports remains
open.
