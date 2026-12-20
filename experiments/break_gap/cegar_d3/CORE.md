# Exact search with an interchangeable core

Let c of the 28 sites be interchangeable under every permutation of
those c sites, simultaneously for q and b. The remaining s sites have
no imposed symmetries. Combine the two fields using the Chinese remainder
theorem. A simultaneous zero is exactly a zero mod 6.

## Why the model covers all coefficients

Write w for the core weight and y for the bits on the special sites.
Every pair has a unique representation

    A(y) + B(y) w + H(y) C(w,2) + g C(w,3)   (mod 6).

The degrees in y are at most 3, 2, 1, 0 respectively. Only A(0) is
fixed to zero. For each special support, core supports with the same
size have the same coefficient, so their contributions sum to the
corresponding binomial factor. Conversely every choice of these functions
gives such a pair. For c ≥ 3 this leaves
3 + 3s + 2 C(s,2) + C(s,3) coefficients per field.

The ordered SAT runs allow all these choices, including arbitrary
pure-core coefficients. The symmetric seed is just a reference for the
coefficient deltas. The upper bound is the total number of coefficients,
so no flip budget binds. The previous 72-flip lower bound is **not**
needed in the full runs. Enumeration also covers symmetric pairs.

## Joint master and counterexamples

For y = 0 require nonzero values at all weights 1 through c. For every
other y require all weights 0 through c. The SAT master stores both fields
separately. A face constraint selects an allowed tuple (A,B,H,g) and
forces all its binary and ternary sums over the special submasks of y.
The initial pool includes the empty, singleton and all-ones special masks.
Each model gets an exact C++ sweep. Learn up to 16 new faces from the
lowest-weight failures. This covers every core permutation of each failure.

A permutation of the s sites sorts the tuples of the s singleton faces.
Weak inequalities allow ties and the pair and triple interactions are
still independently chosen. Thus sorted feasibility equals unrestricted
feasibility within the interchangeable-core model. A zero count triggers
the separate exhaustive verifier before saving a witness.

## Independent enumeration

`profile_scan.cpp` and the small Python reference `core_audit.py` use
no SAT code. Enumerate (B(0),H(0),g) by the empty-mask test. For each
choice, list the triples (A,B,H) allowed at a nonempty mask. Visit masks
in integer order. At mask m every proper submask has already been assigned.
Subtract their contributions from an allowed triple to recover the new
monomial coefficients. The H increment must vanish for |m| ≥ 2, B for
|m| ≥ 3, and A for |m| ≥ 4. Thus masks of weight ≥ 4 require just one
table lookup. If the recursion exhausts all branches, no pair exists for
this split. Python can additionally disable the singleton sort.

At c ≤ 13 the C++ scan identifies g and −g by negating the whole
polynomial. It also breaks singleton ties by comparing coefficients on
interactions with earlier sites in mask order. One can always choose the
next site greedily by the lexicographically smallest such list, headed
by its singleton tuple. A list restricted to the already placed sites
is a prefix of the next comparison. No equality is imposed by this rule.

## Shortcuts for some pure-core choices

Reduce coefficients mod 2 and consider U = (1 + A) B, of degree ≤ 5.
If B(0) is odd then U(0) = 1. If no allowed nonempty triple has A even
and B odd, U would be the origin indicator. Its Boolean degree is s.
This excludes the branch when s > 5. The Python reference also uses the
simpler OR obstruction when every allowed A is odd.

For c = 14, g = 2 or 4, some triples do permit U = 1. The following
additional checks in `unit_obstruction` handle this situation.

* If U = 1 away from zero forces H to have parity opposite to H(0),
  multiply U by 1 + H + H(0) over F₂. This gives the same contradiction
  for s > 6.
* If U = 1 away from zero forces H − H(0) to a single nonzero residue
  mod 3, write this linear form as a signed sum of sites. Make each
  zero coefficient its own block and pair as many opposite signs as
  possible, giving each pair a common bit. On these r block bits alone
  U is the origin indicator, so r ≤ 5. Sum U mod 2 over those bits.
  This extracts their full coefficient, of degree at most d = 5 − r
  on the remaining sites. It equals 1 at zero. Off zero it can be
  nonzero only at weights in one nonzero residue mod 3, since all
  remaining signs agree.
* For s ≥ 12 there are at least 2d + 2 remaining sites. Keep that
  many and set excess sites to zero. Restriction to **positive**
  weights outside the exceptional residue is injective in degree ≤ d.
  Indeed, subtracting the 01 and 10 restrictions on a pair lowers the
  degree by one and shifts the layers by one. At depth j, once all
  swap differences vanish, the function is symmetric. The scanner
  checks full column rank mod 2 of the binomial matrix with columns
  0 through d − j, on weights w from 0 to 2d + 2 − 2j for which
  w + j is positive and outside the exceptional residue. Induct from
  j = d down to 0. The coefficient would vanish identically, a
  contradiction.

All these are finite computations outside Lean. The conclusions require
a genuinely interchangeable core. Merely fixing the seed when all special
variables vanish leaves many more independent mixed coefficients.

## One active special on 21 core sites

When exactly one special is set, and no changed term contains it and
two core sites, the resulting slice has the form

    a + Σ Lᵢ xᵢ + C(w,3)   (mod 6).

Here the Lᵢ are fully independent. The only nonvanishing possibility
is a = 3 and every Lᵢ = 2, the original shifted seed.
`core_audit.py` checks this by growing the histogram of the six labels.
The empty histogram requires a nonzero a. Each extension must be nonzero
on its entire support, and all one-site deletions must have survived.
This tests every subset by induction. Hence any change visible on a
one-special slice requires at least one changed term involving that
special and **two** core sites. The argument leaves arbitrary quadratic
changes open.

## Reproduction

Use the virtual environment and build instructions in [SUMMARY.md](SUMMARY.md).
Run `python ladder.py 19 --last 13` for the 19+7 gate followed by the
two solvers. Each gets its own 180-second limit. The sequence stops
when both time out or an independently verified pair is found.
`python ladder.py 21 --last 13 --method scan` runs just the gate and
the modulo-6 audit. For the earlier fixed-core sweep use
`python -c 'from ladder import gate; from core import series; gate(); series(True)'`.
The smaller Python reference can be run with
`python core_audit.py --unordered 21 20 19` and
`python core_audit.py 18 17 16 15`. The C++ scanner implements the
additional residue test needed for the smaller cores.
