# Degree seven at 78 sites

**The maximum is 77 for pairs invariant under a common partition into
two or three symmetric blocks. Unrestricted N = 78 is UNKNOWN.**
The positive certificate is [the (6,71) pair](witnesses/n77.pair).
Splitting one block gives three. Restricting excess sites to zero preserves
validity, so excluding 78 suffices for every larger size in these families.
These are finite computations and mathematical arguments outside Lean.

## Reduction to seven splits

Write each block size as 9cᵢ + rᵢ with 0 ≤ rᵢ ≤ 8. Reserve cᵢ disjoint
nine-sets in each block. On inputs constant on each reserved set, b is
independent of those new bits by Lucas' theorem (all orders ≤ 7 have
period 9). For any m reserved sets take the coefficient of the product
of their m bits in q, as a function A of the remaining original sites.
It has degree ≤ 7−m. It equals the XOR over the m-cube. Thus A(0) = 1,
since q must be OR on that cube. At any nonzero remaining input where
b vanishes, q must be constant one throughout the cube, so A = 0.

* With m = 7 this forces b² to equal OR on 78−63 = 15 sites, impossible
  in degree ≤ 14 over F₃ by the full monomial. This excludes all 39
  two-block splits, also checked separately by SAT in `profiles.py`.
* Otherwise three blocks require exactly six sets and remainders (8,8,8).
  A is affine, constant plus parity on a union of residual blocks. If
  at most two blocks occur, tie their sites in pairs. A stays one on at
  least 16 independent bits, again impossible for b². Thus A is one plus
  full parity. Every nonzero even residual input must have b ≠ 0.
  In the block elementary basis this also forces the three coefficients
  of q indexed by c + eᵢ to be one. For a linear term of A the degree
  bound permits just one site in each reserved set, with 9⁶ choices.

## Exact residual check

Write residual weights as ℓ + 3h with ℓ,h in {0,1,2}³. By Lucas, each
block order a+3b contributes binom(ℓᵢ,a) binom(hᵢ,b). Hence

    b(ℓ+3h) = D(ℓ)[h,h] + L(ℓ)·h + C(ℓ)

where D lists six ordinary quadratic monomial coefficients affine in ℓ,
and L has degree ≤ 4 in ℓ. The constant part is left free.
[three.py](three.py) exhausts all 3¹⁰ local quadratics, retaining zeros
only at the origin or odd total weight and requiring b(0)=0. The numbers
of possible D at zero, other even and odd ℓ are 84, 169 and 213.
Testing all intercepts and three slopes (pruning by axis and plane
restrictions) leaves **7,866 affine tables**.

For each local zero y, q(y+9u) must equal one for every 0 ≤ u ≤ c
except the origin. Reduce the argument modulo 8 and build binary
linear equations in the 119 nonconstant coefficients using Lucas.
Insert equations common to all choices at each ℓ and remove choices
inconsistent with the joint system until stable. Finally each component
of L and its products by ℓ₁, ℓ₂, ℓ₃ must sum to zero over F₃³. Indeed
degree ≤ 5 leaves some exponent below two in every monomial. Relax
the remaining local moment vectors to their affine hulls and check if
their sum can contain zero by F₃ elimination. Even this relaxation fails.

| Block sizes | After binary equations | After moments |
|---|---:|---:|
| 8,8,62 | 120 | 0 |
| 8,17,53 | 72 | 0 |
| 8,26,44 | 72 | 0 |
| 8,35,35 | 48 | 0 |
| 17,17,44 | 48 | 0 |
| 17,26,35 | 48 | 0 |
| 26,26,26 | 72 | 0 |

Run `python3 three.py` with just the standard library. This enumeration
proves the exclusions. Conflict-limited exploratory runs are unnecessary.

## Calibration and replay

Files in [witnesses](witnesses) start with N, degree bound, first block
size. A line `q i j c` or `b i j c` assigns c to **every** monomial of
those two block orders. A line `+b c s1 ...` or `+q c s1 ...` adds c
on exactly the listed 1-based sites. Omitted coefficients are zero.

* The C++ joint SAT master recovered (4,62) at degree six from zero
  in ten refinements (151 counterexamples). The same oracle uses all
  input bits, prefix counts and individual AND gates for edits.
* At degree seven the symmetric periods 8 and 9 force a common zero
  at 72. Testing multiples of the other period at 71 leaves 1 of 128 q
  and 86 of 2187 b, each combination valid by coprimality.
* At 72 the k=100 run tied outside-site coefficients within each fan
  and charged individual monomials. It found a 70-edit repair in six
  refinements. The separate 71-edit joint check adds x₁x₂ to q and
  x₁x₂ Σᵢ₌₃⁷² xᵢ to b. On that face the ternary shift is 1+w, which
  makes the selected seed nonzero at every weight w. Both are controls.
  The larger radii and broader searches were superseded by the revised target.

Use Python 3.13, python-sat 1.9.dev27, a built CaDiCaL 2.2.0 source tree,
Kissat 4.0.4 on PATH and DRAT-trim (tested at 2e3b2dc).
Set CADICAL to the tree and DRAT_TRIM to the checker executable.

```sh
mkdir -p out
python3 three.py
python3 profiles.py
make
./search out/d6 calibrate
./search out/n71 seed
./search out/n72 target 100 3 tied
./search out/joint joint
python3 verify.py witnesses/*.pair
for f in d6 n71 n72 joint; do
  cmp out/$f.pair witnesses/$f.pair || exit 1
  "$CADICAL/build/cadical" -q out/$f.cnf out/$f.drat
  test "$?" = 20 || exit 1
  "$DRAT_TRIM" out/$f.cnf out/$f.drat || exit 1
done
```

Both proof paths verified the four C++ controls. The independent Python
checker audits degrees and zero constants, groups sites by coefficient-
preserving swaps, evaluates every class-weight tuple and encodes the
common-zero query in one-hot weights for Kissat with DRAT-trim. It also
verified all 504 profiles of the 77-site witness. Generated CNFs and
proofs stay in ignored `out/`. No N ≥ 78 witness is claimed.
