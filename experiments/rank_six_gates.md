# Polar rank six

## Proved in Lean

For a normalized binary cubic with polar rank at most six at every shift
where the cubic equals one, and a weak-OR partner of ternary degree k,
`PolarRankSix.lean` proves both bounds in every arity.

* `polar_rank_six_weakOR` gives N ≤ 8k + 6.
* `polar_rank_six_density_weakOR` gives 482N ≤ 3848k + 3367.

`FourParity.four_parity_gate` bounds the degree of a gate on the common
kernel of four binary equations by ⌊(N − z + 5)/2⌋ for z zero columns.
The first proof pins one zero unit using the Fano cover and Witt reduction.

For the second proof take a ternary origin separator P of degree K and
put h = 4K + 7 − N. A point a is active if a ≠ 0 and P(a) ≠ 0.
Fix an active a and four forms L whose kernel kills its normalized
derivative Qₐ. Any kernel of four forms avoiding simultaneous activity
of b and b+a has at most h zero columns. Indeed its gate times P(x)P(x+a)
is supported on {0,a} and nonzero at 0.

Group units by their 16 labels L(eᵢ). Within each class, one can pin all
units where Qₐ vanishes by replacing one pivot equation with polarization
against a zero unit of that class. Hence every active derivative has at
most 16h zero units. For a nonzero label with more than h units, clearing
the pivot instead forces active b and b+a with L(b) that label. Then
Qₐ(eᵢ+b)=0 throughout the class, so Q_b and Q_{b+a} have complementary
values there. Its size is at most 32h. Summing gives N ≤ (1+15·32)h.
Use K = 2k for the weak-OR pair.

## Checked independently in Python

Run `python3 -B experiments/rank_six_gates.py`. No Lean proof uses these data.

* All 32,768 odd column patterns of four equations give worst imbalance 5
  after pairing equal columns. Exactly 120 size-seven and 420 size-eleven
  patterns attain 5.
* Among 36,000 seeded samples with distinct all-hot rank-six columns, 35,515
  met the gate budget without a shift and 485 with one coordinate. This
  sampling leaves the general distinct-column question open.
* Repeated columns give a genuine obstruction. Index six bits from zero,
  set v = (0,0,1,1,1,0), and use binary arithmetic to define

      q₀(y) = ∑ yᵢ + y₀y₂ + y₁y₃ + y₅(y₂+y₃+y₄)
      Q(x,z) = q₀(x + v·parity(z)),    r = |z| ≥ 1,    N = 6+r.

  The first six coordinates have nonsingular polar matrix and Q factors
  through six bits. Every unit is hot. At N=8 the 144 hot rows of the
  multilinear evaluation matrix have ternary rank 140 at degree 4, still
  140 after adding the origin. At degree 5 the ranks are 144 and 145.
  Thus the minimum gate degree is 5, above the budget 4, even allowing
  arbitrary gates. This is an individual quadratic witness.

## Consequence of the finite checks, outside Lean

In coordinates (y,z) with y = x + v·parity(z), expand a gate as
∑_T χ_T(z) h_T(y) over F₃. Every h_T is supported on the zeros of q₀
and some h_T(0) is nonzero. Characters give a degree-filtered basis since
χᵢ = 1 − 2xᵢ. Distinct frequency pairs stay distinct after the change of
variables. For t = |T| a y-frequency u costs |u|+t when u·v=0, and
|u|+r−t otherwise.

The script checks all 49 pairs of weight caps (a,b) on these two frequency
classes by exact elimination on the 28 zeros of q₀. Both classes must
occur since h_T(v)=0 and h_T(0)≠0 for the chosen T. The minimal feasible
pairs are (2,5) and (4,3). Hence max(a+t,b+r−t) ≥ ⌈(r+7)/2⌉.
The pair (4,3) at t=⌊(r−1)/2⌋ attains this with a single term. The exact
degree is ⌊N/2⌋+1, exceeding N−2⌊N/4⌋ precisely when 4 divides N.

For a character times a function of y, the least physical shift size to
realize T is min(t,1+r−t). One x-coordinate in the support of v can
complement T. At optimal degree D the two caps imply t ≥ r+3−D and
1+r−t ≥ 1+r+2−D. The construction attains ⌊(r−1)/2⌋, so at N=13 and 17
the minimum shift sizes at budget are 3 and 5. These are total shifts,
including the cost of balancing repetitions.
