# Linear combinations of punctured Grams

**PROVED for a class, with small finite checks.** There are quartics
of unbounded analytic and Schmidt rank at K=d=4 for which every
degree-two ternary weight and every individual shift fail. Yet
**two shifts suffice**, by a direct determinant proof.

**PRUNED** as a general high-rank criterion for quadratic weights.
**LIVE LEAD** for combinations of shifts. The unrestricted mod-6
lower bound remains open.

## C++ results

All 33 cases cleared with each of the following families, with 21
singular unweighted cases. No evaluation rank is assumed or computed.

* The quadratic weights used only the five Walsh masks 0,1,2,3,5.
* Three shifts, masks 0,1,2, sufficed as a common basis. Allowing
  other masks gave at most two terms per case.
* The five prior cyclic failures all cleared with the base plus or
  minus shift 1. The quadratic witnesses for seeds 1503,1604,1700,1701
  are single characters at masks 3,5,3,3 respectively. Seed 1901 uses
  1−χ₁−χ₂−χ₃, with subscripts denoting masks.
* Separately, the 25-site example in 5dab29e cleared with base minus
  shift 512, rank 2626. Its previous quadratic certificate works for
  **any** core polynomial with seven parity sites and at least five
  other sites, at K=3. Bentness was unnecessary for that certificate.

## Direct sufficient condition in any degree

Put f=(-1)^q and let C(W) be multiplication by W in the Walsh basis,
compressed to weights ≤K. If the F3 Walsh transform of fW vanishes
through weight 2K, the punctured matrix equals

    2^(N−1) C(W) − W(0) J,        J = all ones.

This follows by expanding the zero indicator. If W uses b sites,
C(W) splits by outside frequency into b-site compressions of radii
0 through K, with radius r repeated binom(N−b,K−r) times. Thus W(0)=0
and invertible small blocks suffice. A parity tail of length >2K
guarantees the Fourier condition for every W independent of that tail.

## Quartic separation

Take t=1 mod 9 positive. Use t disjoint copies of h₁₀, one h₇ and
eleven parity bits, XORed, where h_m(x,y)=x·y⁷ on two m-bit vectors
using field powering and the binary coordinate dot product. Then
N=20t+25 is 9 mod 18. Both power maps permute their fields, hence
each block is bent by summation in x. The whole q is balanced.
Its fourth polar analytic rank grows linearly in t by multiplicativity
of bias on disjoint blocks. Each block has a nonzero fourth polar form
(the polarization of y·y²·y⁴ is the Moore determinant, nonzero on
three independent vectors). Schmidt rank grows too. A product of
lower-degree forms contributes at most six partition terms to the
fourth polar tensor. For r products the bias is at least 2^(-6r).
Force the factor away from the last direction in every term to vanish.
Expose the first three directions successively, imposing each equation
at its last variable, where it is homogeneous linear.

**Two shifts work.** In the first 10-bit x block shift by mask 6.
On the zeros, base minus this shift has weight
W(y)=1−(−1)^(6·y⁷), using field modulus 0x409. W(0)=0. The five
compression ranks are 1,11,56,176,386, all full. The criterion proves
invertibility for every t and therefore origin degree >4.

**One shift fails.** For any nonzero active shift the derivative of
the bent core is balanced. The blocks indexed by four tail sites
are zero before puncturing and lose at most one null dimension.
Tail-only shifts give the base up to sign. Its rank is M−1 because
M=sum_{i≤4} binom(N,i) ≡ 1 ≡ 2^(N−1) mod 3.

### Why every quadratic W fails

In fact this holds for any q on N≥27 sites with N=9 mod 18 and f̂
zero through weight 10 modulo three. The eleven parity sites suffice.
The formula above applies to all quadratic W with scalar 2^(N−1)=1.

1. W must be a sign on the entire cube. Otherwise 1−W² is a nonzero
   polynomial of degree ≤4 killed by the weighted matrix.
2. Homogenize linear Walsh terms with a dummy sign X₀, set to one
   after the argument. Write W as a constant plus edges bᵢⱼ Xᵢ Xⱼ.
   From W²=1, the three products on perfect matchings of any four
   vertices sum to zero. If maximum degree is ≤4 the edges use at most
   five vertices. Indeed, at a maximum-degree vertex v, nonneighbors
   cannot be joined to each other. Normalize incident edges to +1 by
   sign changes. For each nonneighbor, its entries to any two neighbors
   sum to zero, so all vanish for degree ≥3. At degree two at most one
   extra vertex can join both neighbors. Degree one allows one edge.
3. For degree ≥5, edge labels within the neighborhood sum to zero on
   each triangle. Subtract triangles sharing an edge. For fixed j,k
   the differences bᵢⱼ−bᵢₖ on the other neighbors are pairwise negatives
   and there are at least three of them. Thus all internal labels agree.
   A star alone takes all three values. Otherwise, after a possible
   sign change of v, all edges of this clique have the same label.
   Expanding a square shows that up to overall sign
   W=1+(c+Σ εᵢ Xᵢ)², with c=0 or 1 and εᵢ=±1.
4. **At most five sites.** Pad to five and normalize W(0)=1. Enumerating
   signs on the 15 nonempty sets of size ≤2 gives 524 sign quadratics.
   Only 81 have all five compressions invertible. Singular radii <4
   have multiplicity >1. Radius 4 cannot alone be singular since it
   omits one index from an involution whose inverse has the same
   nonzero diagonal as radius 0. For all 81, the sum of entries of
   C(W)⁻¹ is 1 modulo three, so subtracting J makes it singular.
   Multiplicities need only N−5 modulo 9 by Lucas' theorem.
5. **Larger clique with s≥2 unused sites.** Choose j of 0,1,2 if
   s≥5, or of 2,3,4 otherwise, making 1+c²+N−s−2j zero modulo three.
   Take j disjoint same-sign pairs and multiply their character
   differences by a monomial of degree 4−j in unused signs. There
   are enough pairs since for s≤4 the clique has ≥23 sites.
   The paired terms in the square cancel on this product's support.
   Only the stated constant survives compression. The product vanishes
   at the origin for j>0. For j=0 subtract two different such monomials.
6. **s=0 or 1.** Restrict to coefficient vectors constant on mask
   profiles counting positive, negative and unused sites. The punctured
   operator preserves this subspace. All 110 profiles of group sizes
   and c at N=27 give singular restrictions. This covers every N here.
   Each group size matters only modulo 9 and whether it is 0,1,2,3
   or ≥4, by the toggle counts and binomial multiplicities. Reduce
   each large size to 4..12, then add multiples of nine to a large
   size to reach total 27. The two reduced sizes sum to at most 24.

## Exact remaining barrier

Arbitrary diagonal feasibility is equivalent to full column rank of
E by picking an independent row basis. The shift pencil is restricted
to weights in the translate span of f, i.e. Fourier support contained
in supp(f̂) over F3, restricted to the punctured zeros. With full
Fourier support this returns exactly to the rank problem.

For a proposed weight basis B, Cauchy–Binet gives the determinant
polynomial as the sum over M-row sets I of

    det(E_I)² ∏_{x∈I} (Σ_j c_j B_j(x)).

The missing lemma is a nonzero aggregate coefficient modulo three
after reducing c_j³=c_j. One nonzero minor alone gives no such
guarantee. The quartic proof supplies the extra ingredient explicitly,
a local derivative with invertible compressions and a Fourier gap.
High analytic rank alone has not supplied either property in general.

## Reproduction

    c++ -O3 -std=c++17 -pthread experiments/linear_comb_gram.cpp -o linear
    ./linear > linear_comb_gram.tsv 2> linear_comb_gram_checks.txt
    python3 -B experiments/quadratic_weight_obstruction.py

In the TSV c@i denotes coefficient c on mask i. The polar analytic ranks are
exact for cyclic cubics and sampled otherwise. All direct tests use
≤3214 columns. Larger symbolic families use only small blocks.
