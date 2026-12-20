# Unrestricted quadratic weak OR has maximum 10

**For every binary quadratic on 11 bits with zero constant, the origin
on its zero set has ternary degree at least 5.** The proof below is a
finite computation outside Lean. A ternary quadratic partner would give
the degree-four separator `1 - b²`, so no such pair exists. Restricting
extra inputs to zero excludes every larger size as well.

[The 10-bit witness](n10.json) attains the bound. Its binary form is
`e₂`. Both degrees are 2, both constants are zero, and [direct evaluation](verify.py)
finds **0 violations among 1,023 nonzero inputs**. The format lists
`[coefficient, increasing zero-based variable indices]` for each nonzero
squarefree monomial.

The [higher-degree experiments](higher.md) exclude a 117-parameter family
at (3,28) and bound disjoint scalar substitutions at degrees 6 and 7.
They do not decide the unrestricted higher-degree problems.

## Search and proof scope

The base was `origin/main` at `28f115a`. The two comparison tips fetched
from GitHub were `claude/d6-unbalanced-blocks` at `0475176` and
`claude/d7-k4to7-blocks` at `92ca638`. Their exact two- and three-block
maxima are 66 and 77. The former reports unresolved four-block profiles
and the latter lists (26,26,13,13) at 78 as open. The four targets used
here were 11, 28, 67 and 78. No overlap or wreath-product search is used.

[search.py](search.py) encodes every nonconstant singleton and pair
coefficient independently, with one Boolean variable per binary coefficient
and one-hot trits for ternary coefficients. For each new top bit j, add
`c_j + sum_{i in x} c_ij` to the value for the smaller mask x in the
respective field. On each nonzero mask impose `q(x) OR b(x) != 0`.
The only extra restrictions in the direct run are comparison of the
binary coefficient word against every transposition and a prefix sign
choice for b. A lexicographic minimum in each orbit satisfies all the
comparisons. Preferred phases start near a two-parity norm with one
missing edge and never fix any coefficient.

| Run | Variables | Clauses | Result with Kissat 4.0.4 |
|---|---:|---:|---|
| Direct N = 10 | 8,729 | 36,909 | SAT in 5.0 s, independently verified |
| Direct N = 11 | 17,102 | 73,194 | UNKNOWN at 180 s, 6,233,887 conflicts |
| Reduced N = 11 | 59,644 | 217,464 | UNSAT, drat-trim VERIFIED |

The [DRAT proof](reduced.drat) covers the last row. Completeness of the
reduction is established by the graph enumeration and field-arithmetic
checks below. There is no DRAT claim for the timed-out run.

## 1. Work on cuts without assuming symmetry of either polynomial

Write n input bits as `x_i = y_i + y_n` over F₂. The n+1 bits y represent
a cut modulo simultaneous complement. Every permutation of the n+1
vertices fixes the zero cut and induces an invertible binary linear change
of x, preserving binary degree. It also preserves ternary degree bounds
2 and 4. Indeed the characters `(-1)^(u·x)` of weight at most k span
exactly the degree-at-most-k space over F₃, by expanding each sign as
`1 - 2x_i` and conversely. In y, odd supports acquire the extra vertex.
For even k this gives exactly the even supports of size at most k, a
permutation-invariant family.

Represent q in y by the graph of its mixed terms and the colors
`c_i = q(e_i)`. Complement invariance is equivalent to even degree at
every vertex and `sum c_i = number of edges` modulo two, by expanding
`q(y+1)+q(y)`. Deleting the reference vertex recovers the coefficients
in x. Its edges and color are uniquely determined by the others.
In all tables a line `code linear` stores bit `j(j-1)/2+i` for the edge
`i<j` and bit i for the linear coefficient.

On ten bits [polar.cpp](polar.cpp) takes the 12,005,168 unlabeled graphs
on ten vertices from nauty geng and adds the reference vertex adjacent to
the odd-degree vertices. It suffices to retain cases in which the added
vertex has minimum degree, since it could have been chosen at any vertex
of the completed graph. Canonical labeling and deduplication give
1,182,004 even-degree graphs on eleven vertices, including disconnected
ones. The sum of `11! / |Aut|` is **35,184,372,088,832 = 2^45**, the
full labeled count. Every graph gets all 1,024 linear parts.

## 2. Certify the ten-bit list by dual weights

For a fixed polar matrix A, write Q for the pure quadratic and
`f(x) = Q(x) + L·x`. Translating the level set through x back to zero
gives precisely the zero set of `Q + (L + Ax)·y`, by polarization.
Translation complements individual input coordinates and preserves
ternary degree. Thus a single level-set computation tests many linear
parts at once.

[sieve.cpp](sieve.cpp) chooses L modulo the image of A, equivalently by
its restriction to the radical `ker A`. Let W be the kernel of f on that
radical. Every level set is a union of W-cosets. If f is nonzero on the
radical, a radical translation swaps the levels without changing Ax.
Otherwise both levels are tested. On one representative per W-coset,
group the 386 characters of weight at most four by their restriction
to W. On each group reduce the character rows over F₃ and check which
coordinate units lie in the row span. A delta requires the unit in
every group, since Fourier projection on W splits a point mass into
all characters with nonzero coefficients.

The coverage check in [audit.hpp](audit.hpp) makes the elimination
strategy unnecessary to trust. For each graph, it recomputes Q and Ax
from the input edge bits and accepts an omitted linear part only by the
following test on the original 1,024 points.

1. Produce weights g supported on one level of f. Verify the support
   directly and verify by a full ternary Walsh transform that every
   coefficient of weight at most four vanishes.
2. Each x with nonzero weight excludes `L + Ax`. Otherwise a translated
   degree-four separator would pair with g to give both zero and a
   nonzero value.
3. Require every one of the 1,024 linear parts to be covered or printed.
   The code packs 64 combinations of dependencies into words. The
   deterministic pseudorandom choices only propose weights. Missing
   coverage or any failed identity aborts the computation.

Out of 1,210,372,096 graph and linear-part combinations, just
[4,410](q10.txt) remain on 2,037 graphs. A separate calculation in
[separator.py](separator.py) using ordinary monomials on the entire
cube confirms that all 4,410 actually admit a separator. This is a
necessary condition for a pair, not a witness list.

## 3. Lift to eleven bits and check all candidates

Identifying any two y vertices restricts a putative separator to one
on ten bits. The zero cut has a unique preimage on this smaller cube.
On merging i and j the new incident edges are the XOR of the two old
rows outside the pair. The new color is `c_i + c_j + A_ij` modulo two.

[Lift every ten-bit entry](lift.cpp) by splitting each of its 11 vertices.
There are ten free edges from the new vertex to the other vertices and
one free color. Even degree determines the internal edge, then the merge
identities determine everything else. This covers every extension up to
a permutation, including all possible locations of the merged vertex.
The code checks each split by merging it back.

For each of **99,348,480** splits, require every one of the 66 pair
merges to have a signature present in the ten-bit list. The signature
sums a fixed unsigned function of vertex color, degree and number of
colored neighbors, with one extra isolated uncolored vertex. Equal
colored graphs always have equal signatures. Collisions can only retain
extra candidates. There are 1,768 signatures and 264,284 surviving
splits before [canonical labeling](canonical.cpp) of the colored graphs.
This leaves [39 representatives](q11.txt).

None passes the direct monomial test. In addition [duals.txt](duals.txt)
gives `code linear positive-mask negative-mask` for each representative.
Bit x of the two hexadecimal masks specifies weight +1 or −1 at input x.
[reduced.py](reduced.py) checks disjoint masks, g(0)=1, support in Z(q)
and all 562 integer sums `sum_x g(x) x_S = 0 mod 3` for |S| ≤ 4, including
the constant. This contradicts a separator in every case.

The reduced SAT instance keeps the full 66+66 coefficient encoding and
all 2,047 tests. It disables lex and sign restrictions, requires q to
equal one of the representatives, and adds the 39 verified consequences
`sum_x g(x)[b(x)=0] = 0 mod 3` by ternary addition. These hold for
**every** ternary quadratic because `[b=0]=1-b²`. The solver returned
UNSAT and drat-trim verified 355 core lemmas with 134,744 resolution
steps. Both the direct dual check and the reduced SAT proof use the
same exhaustive reduction.

## Replay

Use this directory, Python 3.13+ with the standard library, a C++17
compiler, [nauty 2.8.9](https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz)
built with `./configure && make geng nauty.a`, and
[drat-trim at 2e3b2dc](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985).
The exact nauty version matters for comparing canonical labelings.
Set NAUTY to the absolute build directory and DRAT_TRIM to the checker.
Kissat is needed only to solve afresh.

```sh
export OUT="$(mktemp -d)"
export NAUTY=/absolute/path/to/nauty2_8_9
export DRAT_TRIM=/absolute/path/to/drat-trim
# Quick checks using the supplied tables and proof
python3 -B verify.py n10.json 10 2
python3 -B reduced.py "$OUT/quick" --trim "$DRAT_TRIM"
# Full proof replay, including the audited graph enumeration
JOBS=3 ./replay.sh
# Optional independent regeneration of the final duals and DRAT proof
python3 -B reduced.py "$OUT/fresh" --generate --solve --trim "$DRAT_TRIM"
# Optional direct searches. A timeout exits with status 2.
python3 -B search.py 10 "$OUT/direct10" --seconds 30 --trim "$DRAT_TRIM"
python3 -B search.py 11 "$OUT/direct11" --seconds 180 --trim "$DRAT_TRIM"
```

The generated reduced CNF has SHA-256
`9ae61f4c4498b20320e76fa3e198e0ef555f39951840f168b3b99e0f13ff9cb0`.
The companion proof has SHA-256
`0997e5fefc2e73fe898c6b79b349085c52fa68791d4980da6daf34ae7b132468`.
