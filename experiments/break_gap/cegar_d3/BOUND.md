# Excluding the first 71 flips at N = 28

A flip changes one coefficient over one field. Write the two polynomials
as the seed plus deltas D over F₂ and E over F₃. At weight w the seed
values are Q(w) = [4 ∤ w] and B(w) = C(w,3) − C(w,2) mod 3. Repeated
variables under transposition are allowed. All arguments below concern
this seed and all supports of degree at most three.

The two unchanged-side obstructions are in
[`Deg3SymKill.lean`](../../../Mod6WeakOR/Deg3SymKill.lean).
If D = 0, restrict to unions of seven disjoint 4-sets. Then b² would
represent OR in seven bits over F₃ in degree at most six. If E = 0,
the block sizes 1, 9, 9, 9 instead force q to represent OR in four
bits over F₂ in degree at most three. Both contradict the nonzero
full-degree coefficient of OR.

## Short argument through k = 24

Take a smallest changed q monomial S, of size s. Thus D(S) = 1.
Let β = E(S). For the first w ≥ s with Q(w) = 1 and B(w) = −β,
every w-set extending S must activate a flip whose support is not
contained in S. Otherwise that extension is a common zero.

| s | w for β = 0 | w for β = 1 | w for β = 2 |
|---|---|---|---|
| 1 | 1 | 2 | 3 |
| 2 | 5 | 2 | 3 |
| 3 | 5 | 6 | 3 |

If w = s the case fails at S itself. Otherwise pick one site outside S
from each such additional flip. With at most 28 − w sites picked we
can extend S to weight w while avoiding them all. Hence the total cost
is at least 1 + [β ≠ 0] + 29 − w, always at least 25. This is the
small-budget cut in `attack.py`.

## Stronger argument on singletons and triples

Now take **any** singleton or triple S with D(S) = 1. Again write
s = |S| and β = E(S). Fix these s sites to one. Partition the flips
according to the number of support sites outside S.

* Zero outside costs at least 1 + [β ≠ 0].
* One outside labels each outside site v with the two resulting
  linear coefficients (aᵥ, bᵥ) of the deltas on this face. The cost
  is at least the sum of cᵥ = [aᵥ ≠ 0] + [bᵥ ≠ 0].
* For each flip with two or three outside, join any two of its
  outside sites. The number of edges in the resulting simple graph
  is a lower bound on this part of the cost.

For every independent set I, every subset U of I gives the values

    q = Q(s + |U|) + 1 + Σᵥ∈U aᵥ   (mod 2)
    b = B(s + |U|) + β + Σᵥ∈U bᵥ   (mod 3).

Consequently the six label counts of I must pass the nonvanishing
test for every subhistogram. `permitted` in `bounds.py` enumerates
these histograms by size. A histogram survives exactly when it passes
and every one-site deletion survived.

To lower-bound edges plus label costs, repeatedly select a vertex v
minimizing current degree plus cᵥ and remove its closed neighborhood
of size m. The selected vertices are independent. The sum of degrees
plus costs in this neighborhood is at least m(m − 1 + cᵥ). Internal
edges were counted twice, so the cost removed is at least

    C(m,2) + m cᵥ.

Each edge is charged only on first removal. For a given selected
histogram minimize this sum over positive group sizes totaling 28 − s.
Start each size at one, then take the cheapest remaining increments
cᵥ + 1, cᵥ + 2, … across all groups. Including the internal cost gives

| s | β = 0 | β = 1 | β = 2 |
|---|---|---|---|
| 1 | immediate violation | 77 | 83 |
| 3 | 70 | 75 | immediate violation |

Thus at cost ≤ 69 the delta D vanishes on all singletons and triples.

## The two tight histograms at costs 70 and 71

Only s = 3 and β = 0 remain. Among permitted histograms, just two
have optimized cost ≤ 71. The numbers here index the six labels in
the order (0,0), (0,1), (0,2), (1,0), (1,1), (1,2).

| Selected labels, with repetition | Minimum cost |
|---|---|
| X = 2,2,2,2,2,4 | 70 |
| Y = 0,1,1,1,3 | 71 |

The following small test is `single_repair`. Take two adjacent vertices
v,w with the same label and one representative from each other group,
such that vw is the only edge on these sites. On inputs containing
v,w and any subset of representatives a single flip assigned to vw
can add (1,0), (0,1), or (0,2). It either always applies, never applies,
or depends on one representative being present, since degree is at
most three. Test all these choices on all subsets. No other edge can
contribute, since any activated flip with at least two outside sites
has its assigned edge present.

* **X.** Consider the last selected vertex v of type i and its group
  of size m. Every other vertex w in the group is adjacent to v and
  independent of all previous selections. The permitted histograms
  force w to have label i too, since replacing v must give a permitted
  histogram. The single-flip test fails for i = 2 and i = 4 with the
  other five selections as representatives. Each of the m − 1 edges
  from v therefore requires at least two flips. Adding m − 1 to the
  charge and minimizing again over m gives at least 73 for i = 2
  and 72 for i = 4.
* **Y.** At budget 71 every greedy choice, including every tie break,
  must now yield Y and attain equality in each charge. A selected
  vertex's closed neighborhood must be a clique, and all its vertices
  must tie for minimum degree plus cost. Each could have been selected
  instead and must therefore also have a clique for its closed
  neighborhood. None can be adjacent to a vertex outside this clique,
  since that vertex would then be adjacent to the original center.
  Repeating on the remainder proves the graph is a disjoint union of
  cliques. Every vertex in a clique has the same label, as choosing a
  different representative cannot change Y. The clique of type 3
  has size at least two (a singleton would cost at least 80 in total).
  For two of its members and one representative of each other clique
  the single-flip test fails again. This contradicts equality, which
  requires one flip per edge.

Thus D vanishes on all singletons and triples through cost 71.

## The remaining binary graphs

Let G be the graph of changed q pairs. Write G(x) for the sum of its
edge monomials over F₂. The cubic coefficient on a triple must be
its edge parity since D vanishes there. On Boolean inputs this gives
D = (1 + e₁)G. Let T count the odd triples of G. We have |G| + T ≤ 71.

Choose a vertex v in at most 3T/28 odd triples. Toggle the cut between
its neighborhood and the complement. Vertex v becomes isolated, and
the remaining edges correspond exactly to the odd triples through v.
Write R for the resulting graph, m = |R|, and A for the smaller side
of the toggled cut, of size a. Hence m ≤ 7. Cut toggling preserves all
triangle parities. Summing the number of edges per triple in R gives
26m. A triple with two or three edges loses two when passing to parity,
and each such triple uses at least one distinct pair of edges. Therefore

    T ≥ 26m − 2 C(m,2) = m(27 − m),
    |G| ≥ a(28 − a) − m.

Enumerating these inequalities gives a + m ≤ 2. On even inputs,
D = Σᵢ∈A xᵢ + R(x), since the two cut sides have the same parity.
Exclude a = m = 0 by the unchanged-q obstruction. In each other case
we can leave at least 25 free bits with D = 1 on every even input.

* If a > 0, fix exactly one site of A to one and the rest of A to
  zero. If there is a residual edge, set an endpoint other than the
  chosen one to zero.
* If a = 0, set both endpoints of one residual edge to one. If a
  second edge exists, set an endpoint outside the first edge to zero.

Fix excess sites to zero to leave exactly 25 free. All inputs on this
face are nonzero. On the free weight progression 1 mod 4 in the first
case or 0 mod 4 in the second, the total weight is 2 mod 4. Thus q = 0,
so the multilinear polynomial b² − 1 of degree ≤ 6 vanishes there.

Restriction to either progression is injective in this degree.
Subtracting the 01 and 10 restrictions to two variables lowers the
degree by one, removes two sites and shifts the progression by one.
At depth j, once all these differences vanish the polynomial is
symmetric. Its coefficients are forced to zero if the matrix with
entries C(w,i) mod 3, 0 ≤ i ≤ 6 − j, 0 ≤ w ≤ 25 − 2j, w + j in the
progression, has full column rank. For each progression the ranks
at depths 0 through 6 are 7, 6, 5, 4, 3, 2, 1. This proves injectivity
by induction from depth 6, as in [the interpolation argument](../../parallel_lines28.py).

But at most 71 changed b triples hit at most 71 C(22,3) < C(25,6)
six-sets. Some six-set has all twenty cubic coefficients unchanged
and equal to one. Fixing other variables cannot change a cubic
coefficient. The degree-six coefficient of b² on this set counts
ordered complementary triples and equals 20 ≠ 0 mod 3. Contradiction.

Run `python3 bounds.py` to reproduce the finite steps. This is an
argument with executable checks, outside Lean. The SAT master uses
its consequences as cuts. The sampled point rows alone do not give
these UNSAT results.
