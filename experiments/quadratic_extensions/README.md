# The degree-six gate for cubic extensions

**WIN for the families below. UNKNOWN for general cubics.** At 28 inputs
any binary cubic agreeing with `e₁ + e₂ + e₃` on a linear hyperplane
has unrestricted origin degree at least 7. For a coordinate hyperplane it
is exactly 7, even if every coefficient involving the extra bit changes.
In particular there is no degree-six separator, Boolean-valued separator
of that degree, or degree-three ternary weak-OR partner in these families.

Let `s(x) = [|x| ≠ 0 mod 4]`, let `p` denote total parity, and take
`K = N/4 − 1`. For a fixed coordinate t, the search covers every cubic

    q(t,y) = s(t,y) + t (T(y) + c)

where T is any binary quadratic with zero constant and c is a bit.
There are `2^(1 + (N−1) + choose(N−1,2))` choices, or **2^379** at 28.
This targets all one-bit extensions of a face admitting degree six. For
example, take T to be the sum of all adjacent products along the 27-bit
path, with c = 0. The proof treats the entire coefficient space at once.

## Why use the crossing set?

Write E for Z(q) ∪ S₂ₖ₊₂. For **every** q and degree d ≤ K,
a normalized separator on Z(q) is already one on E. If P(a) ≠ 0 at a
positive shift, the active-shift construction gives a derivative separator
of degree ≤ 2d+1. This also proves equality of feasible sets after imposing
any additional constraint on P. A genuine low-degree survivor and a pointed
dual through K on E are therefore incompatible.

Here we exhibit a large subspace **inside E** and construct its pointed
dual. This proves the lower bound on Z(q) by the implication above.
No candidate in the proved families reaches the conditional search for
a Boolean-valued survivor or a square representation. We make no claim of
a complete listing of S outside the shifts used by the certificates.

## Exact scaling

The origin degrees below are for Z(q) in the entire unsigned coordinate
family above. The shift counts are minima over that family of the size
of the certified subset of S. The derivative degrees are exact on this
subset. The last column gives the coefficients in the upper bound
`(1−t) ∑ cⱼ eⱼ(y)` over F₃, in increasing degree starting at zero.

| N | K | o(Z(q)) | derivative o | min certified shifts | c |
|---:|---:|---:|---:|---:|:---|
| 12 | 2 | 3 | 6 | 256 | 1 2 1 |
| 16 | 3 | 4 | 8 | 4,032 | 1 0 1 2 |
| 20 | 4 | 5 | 10 | 65,536 | 1 2 2 2 1 |
| 24 | 5 | 6 | 12 | 1,047,552 | 1 2 1 2 1 2 |
| 28 | 6 | 7 | 14 | 16,777,216 | 1 0 2 2 0 2 1 |

The upper bound follows by checking tail weights 4, 8, …, N−4 and the
origin. The factor 1−t kills the entire other face. This upper bound is
for the original zero set. A degree-seven separator need not vanish on S₁₄.

## Explicit dual coefficients and exact derivative degrees

The lower bound also allows an extra term `(1+b p(x)) F(x)` for any
linear form F and bit b. For b = 1 this changes each selected weight
from +1 to −1 in the mod-four test. Write B for the polar form of T
and H for the mask of `B(1,·)` on the tail. H has even weight by
alternation. Use shifts a satisfying

    t(a) = 0,   p(a) = 0,   F(a) = 0,   H(a) = 0.

Partition tail bits by their two coefficients in (F,H). Pair consecutive
bits within each class and take the first N/4 pairs. There are at least
`(N−4)/2` pairs since at most three of the four classes have odd size.
Give a union of j chosen pairs mass `2^j mod 3` and all other points mass
zero. Each monomial through K misses a direction, so its moment vanishes.
The empty union has mass 1. We verify support as follows.

* Shifts of weight 0 mod 4 are zeros of q.
* For weight w = 2 mod 4, let M be the mask of B(a,·). Its intersections
  with the shift and with the rest of the tail are both even by B(a,a) = 0
  and H(a) = 0. The normalized derivative is
  `s(x+a)+s(x)+1+t(x)(M(x)+T(a))`. The extra F term cancels.
* Pair within the four tail classes of (a,M). One bit of type 00 remains.
  When T(a) = 0 pair it with t. When T(a) = 1 take t alone. This gives
  N/2 disjoint directions, with even overlap with a, M(x) = 0, and
  p(x) = t(x)T(a) on their unions. The same alternating masses give
  a derivative dual through N/2−1.
* For the matching upper bound, on t = 0 the derivative zeros have
  even weights in both tail blocks of sizes w and N−1−w. Use
  `(1−t) R_w R_{N−1−w}`, where R_m isolates zero on the even m-bit
  points. Fold complementary characters in the Walsh expansion of the
  origin indicator. The coefficient of eⱼ in R_m for j ≤ floor(m/2) is

      2^(−m) (−2)^j ∑_{j≤i≤m/2} (2−[2i=m]) choose(m−j,i−j)  mod 3.

  The total degree is N/2. The checker evaluates every pair of block
  weights directly.

For F = 0 the count for mask weight h sums
`choose(h,j) choose(N−1−h,w−j)` over even j and w = 2 mod 4.
All even mask weights occur, since a matching on the h bits realizes H.
The verifier recomputes the counts by tracking weight mod 4 and overlap
parity one bit at a time.

## Replay and independence

From the repository root with Python 3.10 or newer, run

```sh
python3 -B experiments/quadratic_extensions/generate.py | python3 -B experiments/quadratic_extensions/verify.py
lake build
lake env lean Mod6WeakOR/Axioms.lean
```

The generator emits JSON lines `[kind,N,key,data]`. For a dual, data
contains the direction bitmasks and multiplicative factors. Bit zero
is t. The checker imports no search code. It independently enumerates all
required signatures, rejects duplicate or missing keys, visits every
support point and checks disjointness. Its superset zeta transform checks
all moments on the direction cube. A monomial using an unused coordinate
is zero there. Otherwise its restriction uses exactly the directions
it touches. This covers every ambient monomial, including the constant,
without averaging a putative separator over a permutation group.
The derivative signatures enumerate all even intersection counts and
both values of T(a), including a harmless superset of realizable cases.

| N | moments through K | derivative duals | derivative uppers | E duals | tampered rejected | violations |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 79 | 56 | 3 | 182 | 243 | 0 |
| 16 | 697 | 120 | 4 | 408 | 534 | 0 |
| 20 | 6,196 | 220 | 5 | 770 | 997 | 0 |
| 24 | 55,455 | 364 | 6 | 1,300 | 1,672 | 0 |
| 28 | 499,178 | 560 | 7 | 2,030 | 2,599 | 0 |

Each row also includes one origin upper bound and one count vector.
All 6,045 records pass and changing a coefficient, factor or count in
each record causes rejection.

## Lean scope

[QuadraticExtension.lean](../../Mod6WeakOR/QuadraticExtension.lean)
proves `Extension.cover28` for arbitrary linear selectors L in place of t
and arbitrary binary quadratics T, allowing the extra F term.
`hyperplane_agreement28` recovers T from a transverse derivative of q+s.
`face_exact28` combines this lower bound with the existing face separator.

[QuadraticRestriction.lean](../../Mod6WeakOR/QuadraticRestriction.lean)
also proves coverage for the following families at N = 28.

* A cubic that is quadratic on a hyperplane, on the common kernel of two
  forms with two common zero columns, or of three forms with four common
  zero columns. This includes cubics whose degree-three monomials all
  meet a fixed set of at most three variables, with arbitrary lower terms.
* An arbitrary quadratic plus a cubic in at most nine linear forms.
  The corresponding limits at 12, 16, 20, 24, 28 are 5, 6, 7, 8, 9.

The shift subspace is cut out by m equations. If
`2^m ∑_{j=0}^K choose(N,j) < 2^N`, a common character shift places all
rows of its indicator in degree < N−K. Multiplying by the alternating
sign gives the measure in `Cover.moments`. The theorem `Cover.lower`
uses `separator_iff` to transfer the obstruction to the original zero set.
`Cover.no_partner28` excludes every ternary partner of degree at most three.
The numerical witness stream is independent of these proofs.
