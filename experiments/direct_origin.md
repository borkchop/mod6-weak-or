# Direct ternary certificates and active shifts

**Open.** No worst-case improvement of the logarithmic bound for arbitrary
equal-degree pairs follows from these results. The new obstruction is sharp
for a specified active pivot. There is a separate, degree-independent bound
for almost all choices of the linear part of any binary function.

## Proved in Lean

Write K for separator degree and k for ternary partner degree, so K ≤ 2k
for a weak-OR pair. All three modules work in `Mod6Statements.Design`.

### ActiveSlice

`Slice.difference_low` freezes the coordinates in the shift's support
and takes the difference on the remaining face. A generator that uses no
frozen variable cancels. Every other generator loses at least one variable.
Freezing matters even for a unit shift. On the full cube flipping the bit
in f(x) = xᵢ gives difference 1 − 2xᵢ.

For P taking values in {0,1}, write u and v for its two restrictions.
Over F₃, uv = (v−u)² − u − v. Thus `Slice.active_descent` pays 2K−2 for
K ≥ 2, and erases one coordinate for a unit shift. This applies to 1−F².

`Slice.sharp_unit` realizes equality for every m ≥ 2. Take a selector i
and two blocks A,B of m bits each. Fix b in B and set

    q = xᵢ + OR(B) + x_b · AND(A)                         over F₂
    P = (1−xᵢ) · [A=0] + xᵢ · [B=0],     F = 1−P         over F₃

Both polynomial degrees are exactly m+1. P = 1−F² isolates the origin
on Z(q). Any separator restricts to a delta on A at i=0,B=0, and to
zero on the parallel A-face at i=1,B=e_c for c in B distinct from b.
Their difference needs degree m, so the original separator needs m+1.
The active unit eᵢ has complemented binary derivative identically zero.
After erasing i the remaining origin degree is 2m, even allowing a
completely new separator. This rules out a uniform factor below two for
every prescribed active unit. It leaves adaptive selection and amortization
over many steps open. Here N=2m+1, far from an exponential arity example.

### TwistCorrelation

For a fixed normalized q, let E contain the linear forms L whose twist
q+L has origin degree ≤ K. If two separators are simultaneously nonzero
away from zero, both twisted binary values are one. Their product is
therefore a gate for the difference parity. Multiplying by this parity's
sign fixes the product and shifts its ternary character coefficients.
A nonzero coefficient and its shift both have weight ≤ 2K.

* `Twist.diameter` and `Twist.exceptional_card` give diameter ≤ 4K and
  |E| ≤ ∑_{j≤4K} binom(N,j).
* `Twist.exceptional_volume` gives |E| · 2^N ≤ 3^N · 2^(4K).
  In particular, the fraction with a degree-k partner is at most
  (3/4)^N · 2^(8k). The nonlinear part can be fixed adversarially.
  This says nothing about which side a particular prescribed twist lies on.
* `Twist.permutation_weakOR` gives |T| ≤ 8k if q(x)+q(πx) is parity on T
  for a coordinate permutation π.

For a nonzero degree-t function g supported on a single color of q,
C(a) = ∑ₓ g(x)g(x+a) has degree ≤ t as a function of a. Its unnormalized
ternary character transform is the square of that of g, so C is nonzero
even if C(0)=0. At a with C(a) ≠ 0 the derivative sign pairs nontrivially
with a degree-2t test. `Twist.many_directions` guarantees at least
2^(N−t) such directions when t ≤ N. `Twist.separator_directions` does
this for arbitrary q at t=K+1 by multiplying the separator by one bit
to remove the origin.

For a quadratic G the derivative sign is a character up to sign. Hence
these polar rows have weight ≤ 2t. If the radical has size ≤ 2^c,
`Twist.quadratic_gate_volume` and `Twist.quadratic_gate_rank` give

    2^(N−t) ≤ 2^c ∑_{j≤2t} binom(N,j)    (t ≤ N)
    83N ≤ 200c + 600t.

In particular `Twist.quadratic_permutation_weakOR` gives
83N ≤ 200c + 2400k when q(x)+q(πx)=G(x), for arbitrary binary degree.
This is useful for small radical dimension. Large rank of the leading
part of q alone does not imply the stated quadratic difference.

### LayerCorrelation

Put p=3^a. The indicator of p dividing the weight has ternary degree
at most p−1 by Lucas's theorem applied to binom(w+p−1,p−1).
For coefficients c_U on coordinate faces U with |U| ≥ K+p, define

    μ(T) = (−1)^|T| [p divides |T|] ∑_{U ⊇ T} c_U .

`Layer.dual_moments` shows that every moment through K vanishes by taking
the alternating face sum of the mask times the test polynomial.
Require nonzero total mass of the face coefficients and zero containment
sums on positive multiples of p where q=1. Then μ lives on Z(q) with
μ(∅) nonzero. `Layer.excludes_separator` and `Layer.weakOR_bound` give
o(Z(q)) > K and 2k > K. The conditions are finite linear equations in
the face weights. There is no derivative iteration or dependence on d.
Existence of suitable face weights is the missing uniform statement.

## Checked in exact finite-field computations

Reproduce from the repository root with assertions enabled.

```sh
c++ -O3 -std=c++17 experiments/origin_interpolate.cpp -o .lake/work/origin_interpolate
python3 -B experiments/direct_origin.py > experiments/direct_origin.tsv
python3 -B experiments/active_slice.py
python3 -B experiments/layer_certificate.py > experiments/layer_certificate.tsv
python3 -B experiments/mixed_faces.py > experiments/mixed_faces.tsv
```

Each column below is **one** function per arity. Tₑ is the absolute
trace of x^e in the polynomial basis for the first modulus with primitive
residue x. R_d is a seeded random ANF of degree d conditioned on maximum
rank of the map sending a direction to the degree-(d−1) part of its
difference. All 64 functions have the requested degree and maximum rank
for this test (N−1 for odd-dimensional quadratics and N otherwise).
This rank is only a first contraction test.

| N | T₇ | T₁₅ | T₃₁ | R₂ | R₃ | R₄ | R₅ | R₆ |
|---|---|---|---|---|---|---|---|---|
| 8 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| 9 | 5 | 4 | 4 | 5 | 5 | 4 | 4 | 5 |
| 10 | 5 | 5 | 4 | 5 | 5 | 5 | 5 | 5 |
| 11 | 5 | 5 | 5 | 5 | 5 | 6 | 6 | 5 |
| 12 | 6 | 6 | 6 | 6 | 6 | 6 | 6 | 6 |
| 13 | 6 | 6 | 6 | 7 | 7 | 7 | 6 | 6 |
| 14 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 |
| 15 | 7 | 7 | 8 | 8 | 8 | 7 | 8 | 7 |

The C++ program solves for values on allowed low-weight points by
ternary interpolation. Python independently checks the separator P and
complementary gate g on the entire cube, checks their degrees sum to N,
and verifies every moment below K of μ(x)=(−1)^wt(x)g(x) by superset
sums. These are two-sided certificates of the individual minima. In 21
samples the binary ones outnumber the zeros, so a half-cube cap on the
ones cannot be assumed from this rank test.

The solver favors a free unit when possible. All 64 chosen optimum
separators have an active unit, and all first differences on the erased
face have degree K−1. The actual first product has degree 2K, 2K−1,
2K−2, 2K−3 in 13, 23, 25, 3 cases respectively. Those P are unrestricted
ternary separators. The Boolean hypothesis of the overlap theorem matters.
For the second pivot we take the least-weight active point of the actual
first product, breaking ties by mask. In each step we erase the lowest
set bit of the pivot. Only 7 of 64 second pivots have weight one.
For the 32 quartic and quintic samples the exact second refit degree
minus K is 0 in 10 cases, −1 in 20, and −2 in 2. These ratios concern
the resulting (N−2)-bit faces. They do not imply a uniform choice theorem.

The separate face solver uses p=3 and all faces of a fixed size w.
When w is divisible by three a hot top point forces its face weight to
zero, so that face is discarded. The success counts for w=6,7,8,9
were 51/64, 32/64, 0/64, 1/56. Failure only rejects that fixed face size.
For N=15, T₃₁, w=9, the 2,708 zero faces against 2,564 hot columns of
weights 3 and 6 yield 1,691 nonzero face weights. The resulting 3,631-point
dual proves o ≥ 7 using only weights 0,3,6,9. The unrestricted optimum
is 8. Verify the saved face list directly without solving again.

```sh
cd experiments
python3 -B - <<'PY'
import csv
from layer_certificate import families, verify
q = next(q for kind, d, _, q in families(15) if kind == "trace" and d == 5)
with open("trace31_faces.tsv") as f:
    c = {int(row["face_mask"]): int(row["weight"]) for row in csv.DictReader(f, delimiter="\t")}
assert len(c) == 1691 and verify(15, q, 9, c) == 3631
PY
```

### Mixing face sizes

`mixed_faces.py` fits a ternary function h with h(0)=1 vanishing on
the hot points of weight divisible by three. The program takes the upper
Möbius transform to produce coefficients c on faces, verifies their
containment sums equal h, then checks the support and all claimed moments
of the resulting dual directly. Each output is a finite certificate for
the same Lean criterion.

Combining faces improves 36 of 64 lower bounds over the four individual
sizes tested (counting no certificate as 0). It reaches the exact minimum
on 7, falls short by one on 54, and by two on 3. The eight mixed lower
bounds at N=15 in table order are 6, 7, 7, 7, 7, 6, 7, 6. All data and
the seeded choices are in the companion TSV files.

## Open next step

Focus on the exceptional linear twists. For p=3, take rows indexed by
all U with |U| ≥ K+3 and columns indexed by nonempty hot T of weight
divisible by three. The entry is [T ⊆ U]. The target is to show the
all-ones vector lies outside the column space at K growing faster than
log N. A separating row combination would be precisely a Layer.Certificate.
Use the binary constraint that the sum of q over each face of dimension
above d vanishes modulo two. The interpolation solver currently uses only
the colors on the grid and discards those constraints. The unit example
shows why a proof based solely on a better single-pivot refit cannot
give a uniform improvement.
