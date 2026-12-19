# Degree 3 and 4 punctured Gram test

Build with `c++ -O3 -std=c++17 -pthread experiments/punctured_gram.cpp -o gram`.
Run `./gram 10 4` to reproduce `punctured_gram.tsv`. The arguments set
dense samples per (n,d) and worker count. All 136 rows have M <= 5000.
K=4 first exceeds the cap at n=19 (5036), K=5 at n=16 (6885).

| Family | Instances | Defect 0 | Defect 1 | Defect 2 | Separators |
|---|---:|---:|---:|---:|---:|
| Dense, K=d | 80 | 51 | 28 | 1 | 0 |
| Dense cubic, K=4 | 30 | 20 | 10 | 0 | 0 |
| Trace of x^7 or x^15 | 11 | 5 | 6 | 0 | 0 |
| Bent or semibent | 11 | 5 | 5 | 1 | 0 |

Every evaluation matrix in the table has full column rank. The low-rank
controls at n=16 have defects 119 and 1380 for e1+e2+e3 and 380 and 923
for x0 times e2(rest), in K=3,4 order. Only the symmetric control at
K=4 admits a separator. Its evaluation rank is 2501 of 2517.

## Exact rank and weights

The integer Walsh transform of the punctured zero indicator at S xor T
gives the Gram entry modulo three. Packed ternary elimination gives its
kernel. Since ker E is contained in ker G, evaluating that kernel on the
punctured zeros gives exactly the defect as the dimension of the image.
Carrying the evaluation at zero through this elimination tests whether
the all-ones row increases rank. A 1 in the separator column means yes.

For each of the 39 singular dense instances, shift_ranks records ranks
with diagonal entries (-1)^q(x xor 2^j), trying j=0,1,... independently
until full rank. The first successes at j=0,1,2,3 number 25,8,4,2.
This is a sample result.

A deterministic correction always suffices. The pivot inputs from the
kernel evaluation give rows of E independent modulo row(G), since
row(G) annihilates ker G. Flipping their diagonal entries to -1 adds
the sum of their outer products in F3. If U has those rows and
(G+U^T U)v=0, independence modulo row(G) forces Uv=0 and then Gv=0.
Together these mean Ev=0. Thus the rank reaches rank(E), using the
fewest possible sign flips by the rank-one bound. The script recomputes
this rank for every deficient case. flip_masks lists the chosen inputs
as decimal bitmasks. A dash indicates an empty list or untested shifts.

## Sampling

Dense ANF coefficients through degree d are independent pseudorandom
bits except for the zero constant. The code checks actual degree by
Möbius transform and verifies the full field generator cycle for each
trace modulus, including 131081 at n=17. Bent controls use a triangular
permutation, with a linear extra variable in odd dimension.

Divide abs_bias_numerator by 2^n for exact absolute sign bias.
polar_est_bits is a proxy for analytic rank of the degree-d polar tensor.
It takes minus log base two of mean 2^(-binary matrix rank) over 1024
sampled contractions in d-2 directions, integrating the final two
directions exactly. Rare low-rank samples can affect this estimate.
Neither the estimate nor the empirical success of the shifts gives a
worst-case lower bound.
