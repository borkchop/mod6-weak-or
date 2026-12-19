# A based two-shift obstruction for block cubics

Let t >= 4, n = 3t, and q(x) = sum_i x_{i,1} x_{i,2} x_{i,3}
over F2, with t disjoint blocks. Put f_a(x) = (-1)^q(x+a), viewed
in F3. Let Z* = {x != 0 : q(x)=0}, and let E have rows indexed
by Z* and columns chi_I(x)=(-1)^(sum_{j in I} x_j), |I| <= 2.
Write G_a = E^T diag(f_a) E and m = 1+n+binom(n,2).

**Claim.** rank(E)=m, but for every nonzero a and c in {+1,-1},
G_0+c G_a is singular over F3. The top-polar bias of q is
(11/32)^t, so its analytic rank grows linearly in t.

This rules out a universal *based* two-shift witness at K=2, even
with full evaluation rank and unbounded analytic rank. It says
nothing about pairs G_b+c G_a with both shifts nonzero, the general
shift-span determinant, or the unrestricted mod-6 lower bound.

## Kernel construction

Fix a and put R=f_0 f_a=product_i R_i, where R_i=f_i(x_i)f_i(x_i+a_i).
Let r be the number of nonzero blocks of a. In each block choose
two coordinates j,k on which a_i has equal bits, and let l be the
third. Set L_i=chi_j-chi_k and D_i=chi_l L_i. The only points where
R_i=-1, when a_i != 0, are 111 and 111+a_i; L_i vanishes at both.
Thus R_i L_i=L_i and R_i D_i=D_i. Also L_i(0)=D_i(0)=0.
Each D_i is a nonzero combination of two pure degree-2 characters.

For any P with P(0)=0 and any Walsh character Q of degree <=2, the
bilinear form of G_0+cG_a is
  (1/2) sum_x (1+f_0)(1+c f_a) P Q
= (1/2) sum_x (1+c R+f_0+c f_a) P Q,                    (1)
where the sums are in F3 over the full cube. The puncture contributes
zero. In a block, sum f_i = sum f_i(.-a_i) = 6 = 0. Also
sum R_i / sum 1 equals -1 for a_i != 0 (4/8 in F3), and +1
for a_i=0.

For P=D_i, the f_0 and f_a moments in (1) vanish: P and Q touch
at most three blocks, leaving one untouched. Walsh orthogonality
and R_i D_i=D_i give
  sum R D_i Q = theta_i sum D_i Q,
  theta_i = (-1)^(r - 1_{a_i != 0}).
Indeed either Q is a degree-2 character in block i, in which case
the ratio comes from the other blocks, or both moments vanish.
Equation (1) therefore kills D_i when c=-theta_i.

If 0<r<t, choosing i active and inactive gives opposite theta_i,
hence a kernel vector for each sign. If r=t, all D_i give the same
sign. For the other sign choose P=L_i L_j for distinct blocks.
The shifted and unshifted f_i are invariant under swapping the two
coordinates in L_i, so their moment against L_i is zero unless Q
touches that block. If Q touches both i and j, another block remains
untouched; thus the f_0 and f_a terms still vanish. Orthogonality
gives sum R P Q = (-1)^(t-2) sum P Q, with P(0)=0. This ratio is
opposite to theta_i=(-1)^(t-1), giving the remaining sign.

## Full evaluation rank and polar bias

A multilinear F3 polynomial of degree <=2 vanishing on Z* vanishes
on all weight-1 and weight-2 points. These force it to be
  d (1 - sum_j x_j + sum_{j<k} x_j x_k).
A weight-3 point meeting multiple blocks is also in Z*, and the
displayed polynomial takes value d(1-3+3)=d there. Hence d=0
and E has full column rank. Walsh and monomial bases are related
by an invertible degree-preserving change of basis over F3.

For one cubic block, its trilinear polarization has bias 22/64:
the relevant pairs of vectors are the 22 dependent pairs in F2^3.
Bias factors across disjoint blocks, giving (11/32)^t.

At t=4, K=2, numerical sweeps of all 34 nonzero shift orbits under
block and within-block permutations found maximum rank 72/79 for
either sign. Those sweeps reused the repository's packed rank
routine; they are a finite check, not the proof above. The proof
sketch was checked independently by Grok Bot; arbitrary pairs and
larger K remain open.
