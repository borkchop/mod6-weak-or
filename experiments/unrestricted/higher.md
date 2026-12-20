# Beyond degree two

Neither search produced a new record. These are exclusions for specified
families, with no symmetry imposed within a gadget or on the partner of
the incidence polynomial. They are not unrestricted upper bounds.

## Degree three on 28 sites

Label 27 sites by the three base-three digits of 0 through 26 in
AG(3,3). The last site is separate. Allow all 117 affine lines L to
carry unrelated ternary coefficients, including zero. Test

    b = 2 e₂ + e₃ + sum_L c_L prod_{i in L} x_i

where the elementary symmetric terms use **all 28 sites**. The initial
part extends the 27-site seed. On 27 bits its zero weights are 0, 1 and
5 modulo 9, and the binary seed is one off the multiples of four.
On 28 bits the unmodified pair misses the all-ones input.

**All 3^117 choices fail against unrestricted binary cubics.** The
proof uses only binary linear algebra. There are 3,682 nonconstant
monomials of degrees one to three. At every nonzero x with b(x)=0
their coefficient vector must evaluate to one. An odd collection
of such points with every monomial appearing an even number of times
is a contradiction.

[affine28.py](affine28.py) samples inputs and accumulates binary
equations until it extracts a contradiction. A separate checker on
tuples of sites verifies the odd size, ternary values and parity of
every monomial. It rejects a point containing any still-undetermined
line. Sampling affects only how fast the certificate is found.
A failed search raises an error.

| Nonzero coefficients fixed | (1,1) | (1,2) | (2,2) |
|---|---:|---:|---:|
| Parallel lines | 1,793 | 1,799 | 1,799 |
| Skew lines | 1,847 | 1,775 | 1,799 |
| Meeting lines after excluding disjoint lines | 1,817 | 1,871 | 1,813 |

Entries count points in checked contradictions. To justify coverage,
a pair of distinct affine lines is parallel, skew or meeting. In the
parallel case a direction and an offset give two independent vectors.
In the skew case the two directions and an offset are independent.
Meeting lines give two independent directions at their intersection.
Extending to bases gives affine equivalence within each ordered type,
including equivalence after swapping the lines. Hence checking three
nonzero coefficient pairs in each row suffices.

The first two rows allow every other coefficient to be free. Consequently
all nonzero lines must intersect pairwise. For the third row only lines
meeting **both** fixed lines can still be nonzero. The single-line
certificates have 1,825 and 1,847 points respectively. With no active
line, take all 15 nonempty unions of disjoint sets of sizes 1,9,9,9.
This finishes the cases. The argument does not require the coefficient
assignment to be invariant under any affine map.

## Disjoint scalar substitution at degrees six and seven

The calculation in [composition.py](composition.py) rules out the
following construction even if the two outer polynomials can be chosen
freely subject to the degree and zero conditions.

* Use disjoint sets of mᵢ input bits for weak-OR gadgets (qᵢ,bᵢ).
  Both degrees are at most three, and each bᵢ has some **nonzero**
  input where it vanishes. This is automatic for mᵢ ≥ 7, since
  otherwise 1−bᵢ² represents the origin on the whole cube in degree six.
* Feed the scalar outputs qᵢ to the binary outer polynomial and bᵢ to
  the ternary one. Both outer degrees are at most r, either 2 or 3.
  Also allow raw bits z read by both outer polynomials, and a further
  t sites read only by the ternary side through arbitrary zero-constant
  functions of those sites. All inputs are disjoint. Both final degrees
  on the original bits must be at most d.
* The arity cap in the table applies only to gadgets whose **binary**
  degree is three. In particular, using 27 in the first column makes
  no assumption that the unrestricted cubic maximum equals 27.

| Final d | Outer r | Cubic arity ≤ 27 | ≤ 28 | ≤ 29 | ≤ 30 |
|---|---:|---:|---:|---:|---:|
| 6 | 2 | 60 | 62 | 64 | 66 |
| 6 | 3 | 62 | 64 | 66 | 68 |
| 7 | 2 | 62 | 64 | 66 | 68 |
| 7 | 3 | 71 | 73 | 75 | 77 |

These are upper bounds, with no attainability claim. In particular
even a new 28-site cubic gadget would be too small here. The model
does not cover several outputs per gadget, or small gadgets whose
ternary output already separates the origin and whose binary output
is also used nontrivially, apart from raw bits.

### Why the bounds hold

Let k be the gadget count and aᵢ the actual binary degrees. On the two
settings zero and a chosen nonzero root of bᵢ, the binary output is the
corresponding bit. Set all extra sites to zero. The outer binary
polynomial Q must therefore be OR on these k bits. Its full monomial
forces k ≤ r and sum aᵢ ≤ d. Indeed choosing a top monomial of each
qᵢ gives a product that cannot be contributed by a term missing a
gadget, since the input sets are disjoint and aᵢ ≥ 1.

Take the coefficient D(z) of the product of the k gadget bits in
1+Q. It equals one at zero and has degree at most

    h = min(r−k, d−sum aᵢ).

The same top-monomial argument proves the second bound even if
substitution causes cancellations elsewhere. At a nonzero z where
the ternary outer polynomial with all gadget and extra inputs zero
vanishes, Q must be one for every setting of the k selected bits.
Thus D vanishes there. This leaves a weak-OR pair of degrees (h,r)
on z, with binary part 1+D. For h = 0,1,2,3 the raw site caps are
respectively 2r, 4r+1, 6r+2 and floor((56r+17)/5). Use 10 at (2,2)
by the [unrestricted result](README.md).

Here are the separator estimates behind those caps. Let sᵢ be the
least ternary degree of a delta at zero on Z(qᵢ). Each sᵢ ≤ 6 by
1−bᵢ². The lower bounds for binary degree a on m sites are

* a = 1 gives floor(m/2). Pair coordinates with coefficient one and
  tie each pair. Together with all zero-coefficient sites this gives
  at least floor(m/2) free bits on which the separator is a full delta.
* a = 2 gives floor(m/3) by the [quadratic bound](../../Mod6WeakOR/KernelAcid.lean),
  and at least 5 for m ≥ 11 by the computation here.
* a = 3 gives ceil((5m−17)/28) by the [Fano bound](../../Mod6WeakOR/FanoWeight.lean).

For the raw sites substitute s ≤ 2r, also using the full delta degree
when h = 0. For inner slots sᵢ ≤ 6 gives the arity bounds 13, 20 and 37
before imposing a smaller cubic cap.

Finally fix z=0. On the product of all Z(qᵢ) and the whole t-bit cube,
the binary side vanishes identically. The final 1−b² must restrict to
the point mass on that product, so

    t + sum sᵢ ≤ 2d.

For each positive sᵢ choose a linear functional on functions on Z(qᵢ)
that kills every degree below sᵢ and takes value one on the point mass.
Such a functional exists by the definition of sᵢ. For zero cost use
evaluation at zero. Take their tensor product with the full-monomial
coefficient functional on the t bits. It takes value one on the product
delta but kills every monomial below the displayed total cost.
The program maximizes total size over all allowed degree profiles and
arities, charging only the proved lower bounds for these costs.

Run both checks using standard Python from this directory.

```sh
python3 -B affine28.py
python3 -B composition.py
```
