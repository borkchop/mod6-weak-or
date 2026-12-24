# Wave 52C: high-rank recursion and Z/6Z matching-vector lifts

## Verdict

No verified construction in this wave has weak-OR degree `o(√N)`, matching-vector
exponent `c > 1/2`, or a matching-vector exponent above the repository value
`c = 0.475`.

The best re-verified equal-degree symmetric weak-OR lengths are the known values
`W(d)` for `d ≤ 8`, ending at `W(8) = 80`. The best re-verified block witnesses
remain the stored two-block pairs, including `d = 6`, `N = 66` and `d = 9`,
`N = 153`. Along `d = 1..8`, `W(d)/d²` falls from `5` to `1.25`. The
Bhowmick–Lovett and modulus-splitting pairs cover every tested `N ≤ 64` and keep
degree `Θ(√N)`.

The best verified matching-vector exponent on the covering-pair route is still
the recorded `c = 0.475`. A fresh exhaustive box `d2 ≤ 4`, `d3 ≤ 6` has maximum
`λ = 1.75 < 2`. Finite slice families were verified, including an off-orbit
extension from `M = 126` to `M = 219` in dimension `46`. Those finite sizes do
not determine the asymptotic exponent.

No Lean module is added.

## Setting

A weak-OR pair on `N` Boolean variables is a binary polynomial `h` and a ternary
polynomial `F`, both with value `0` at the origin, such that every nonzero input
is nonzero for `h` or for `F`. The Wave 47–51 notation writes the binary side as
`g = 1 + h` with `g(0) = 1`. The two conventions describe the same pairs.

The symplectic rank of `h` is the rank over `F₂` of the polar form of its
quadratic part. The zero-subspace dimension is the largest `k` such that some
`k`-dimensional linear subspace lies in `{x : h(x) = 0}`.

A local constraint recorded for this wave, and not re-proved here, says that a
pair whose binary side has symplectic rank at most `2` satisfies `N ≤ 4s + 2`.
The audit below asks a different question: whether the constructions that
already reach the known finite records are low-rank, and whether raising the
rank lets a recursive composition beat square-root degree.

## Audit of the current constructions

Symplectic rank and zero-subspace dimension were computed on the full cube when
`N ≤ 12`, and on the first `12` coordinates when the witness is longer. For the
two-block witnesses the quadratic polar rank was also computed on the full
coordinate set from the expanded quadratic coefficients.

| Construction | `N` used for the cube audit | symplectic rank of the quadratic part | largest zero subspace |
|---|---:|---:|---:|
| symmetric `d = 1`, `W = 5` | 5 | 0 | 4 |
| symmetric `d = 2`, `W = 8` | 8 | 8 | 4 |
| symmetric `d = 3`, `W = 27` | 12 | 12 | 5 |
| symmetric `d = 6`, `W = 62` | 12 | 12 | 2 |
| symmetric `d = 8`, `W = 80` | 12 | 12 | 1 |
| Bhowmick–Lovett at `N = 9` | 9 | 8 | 4 |
| modulus-splitting pair at `N = 9` | 9 | 8 | 4 |
| two-block `d = 6`, blocks `(4, 62)` | full quadratic rank 62 | 62 | face-12 subspace 4 |
| two-block `d = 7`, blocks `(6, 71)` | full quadratic rank 70 | 70 | face-12 subspace 6 |
| two-block `d = 8`, blocks `(8, 80)` | full quadratic rank 80 | 80 | face-12 subspace 4 |
| two-block `d = 9`, blocks `(2, 151)` | full quadratic rank 152 | 152 | face-12 subspace 1 |
| squares family, `d = 2`, `s = 2`, `N = 10` | 10 | 8 | 6 |

The degree-`1` symmetric pair is linear, so its quadratic rank is `0` and its
zero set contains the even-weight hyperplane of dimension `4`. From degree `2`
onward the audited symmetric, Bhowmick–Lovett, modulus-splitting, and two-block
binary sides already have quadratic symplectic rank equal to `N` or `N - 1` on
the audited coordinates. The two-block records are high-rank. Their stall is
visible in the length table, not in a rank-`≤ 2` collapse.

The squares family at `d = 2` also has high quadratic rank `8` on `10`
coordinates, and its zero set still contains a linear subspace of dimension
`6`. High symplectic rank alone does not remove a large zero subspace.

### Symmetric lengths recomputed exactly

| `d` | `W(d)` | `W(d)/d²` |
|---:|---:|---:|
| 1 | 5 | 5.000 |
| 2 | 8 | 2.000 |
| 3 | 27 | 3.000 |
| 4 | 36 | 2.250 |
| 5 | 53 | 2.120 |
| 6 | 62 | 1.722 |
| 7 | 71 | 1.449 |
| 8 | 80 | 1.250 |

These agree with the values already recorded on `main`. The ratio is compatible
with degree `Θ(√N)` and does not increase with `d` after `d = 3`.

### Published square-root constructions

The Bhowmick–Lovett Appendix A pair for modulus `6`, and a modulus-splitting
pair with `2^a 3^b > N`, were rebuilt as binomial coefficient lists and checked
on every weight `1..N` for `N ∈ {9, 16, 25, 36, 49, 64}`. Every instance covers.
The recovered degrees stay within the published square-root bounds. At `N = 64`
the Bhowmick–Lovett pair has degree `15` and the modulus-splitting pair has
degree `8`. Neither family has `N/deg²` growing without bound on this range.

## Recursive and high-rank weak-OR attempts

Each candidate below was evaluated on the full cube or on the full block-weight
box.

| Candidate | Parameters | Result | Obstruction |
|---|---|---|---|
| Direct sum of two copies of the degree-`2` symmetric pair | block `4`, `N = 8`; block `8`, `N = 16` | common zero | values of the two blocks cancel over `F₂` and over `F₃` |
| Product of two copies | block `8`, `N = 16`, degree `4` | common zero at block weights `(0, 1)` | the product vanishes as soon as one block is a zero of the inner pair |
| Sum of inner block values, outer weight cover | inner length `4`, `3` copies; inner length `6`, `4` copies | common zero | a nonzero block can be invisible to the summed ternary side, and the outer binary value can vanish |
| Matching quadratic `x₀x₁ + x₂x₃ + …` | `N = 4`, ternary degree `2` | pair found | `N = 4` is below the symmetric length `W(2) = 8` |
| Same matching quadratic | `N = 6, 8`, ternary degree `2` or `3` | not searched exhaustively | the ternary monomial count exceeds the exhaustive cap of this wave |
| Bhowmick–Lovett / modulus pair at `N = 12`, binary side xor a matching quadratic | degree stays `7` | `720` common zeros with the old ternary partner | raising the quadratic rank of a covering binary side destroys the cover unless the ternary side is rebuilt |

The direct-sum and product rows are the natural recursions in which length
multiplies. In both rows the degree either stays fixed and the pair fails, or
the degree doubles while a one-block zero remains a common zero. That is the
opposite of a degree saving.

The matching-quadratic pair at `N = 4` is a genuine high-rank pair: the binary
side has symplectic rank `4`. It does not improve any recorded length.

## Matching-vector lifts

A slice family was built from a covering pair by the substitution
`r ↦ g(w - r)`. The resulting `Z/6Z` polynomial vanishes at the slice weight
`w` and is nonzero at every intersection size in `{0, …, w-1}`, including the
empty intersection. The stored families passed the independent inner-product
check.

| Family | universe | slice weight | `M` | dimension | status |
|---|---:|---:|---:|---:|---|
| degree-`2` cover | 9 | 5 | 126 | 46 | verified |
| degree-`2` cover | 10 | 6 | 210 | 56 | verified |
| degree-`2` cover | 11 | 6 | 462 | 67 | verified |
| degree-`3` cover | 12 | 5 | 792 | 299 | verified |
| off-orbit insertion on the universe-`9` slice | 9 | 5 | 219 | 46 | verified |
| union of weights `w` and `w-1` | 9, 10, 11, 12 | — | — | — | rejected: the slice polynomial is nonzero at `w-1`, so the smaller slice is not isotropic |
| concatenation product of the universe-`9` slice with itself | — | — | 15876 | 92 | not accepted: residues from the two factors can sum to `0` mod `6` |
| one-coordinate CRT probe | `m = 6, 8, 10, 12` | — | 0 | — | the greedy pattern produced no pair |

The off-orbit step starts from the verified universe-`9` slice and inserts
pairs whose vectors differ from an existing vector in one coordinate, or have
support size `1`. It is a finite enlargement. The slice construction itself
remains the Grolmusz–DGY pipeline, whose covering constant satisfies
`c = λ/4`. With `λ < 2` on the checked symmetric boxes, that pipeline stays
below `c = 1/2`.

The finite quantity `ln(M) ln(ln m) / (ln m)²` equals about `0.498` on the
universe-`11` slice. That number is a small-dimension statistic. It is not an
estimate of the asymptotic exponent, and it is not a proof that `c` exceeds
`0.475`.

## Best verified parameters

| Target | Best verified value in this wave | Comparison |
|---|---|---|
| equal-degree symmetric weak-OR | `(d, s, N) = (8, 8, 80)` | matches the standing `W(8)` |
| two-block weak-OR, rechecked | `(6, 6, 66)`, `(7, 7, 77)`, `(8, 8, 88)`, `(9, 9, 153)` | matches the stored witnesses |
| unequal-degree squares pair | `(d, s, N) = (4, 2, 16)` | the Wave 48 family `N = 3d + 4` |
| high-rank matching pair | `(2, 2, 4)` | finite, below `W(2) = 8` |
| matching-vector exponent | `c = 0.475` remains the asymptotic record | this wave does not exceed `0.475` and does not cross `1/2` |
| finite MV size stored here | `M = 462` in dimension `67`; off-orbit `M = 219` in dimension `46` | finite only |

## Exact obstructions

1. Symmetric length grows on the square-root scale through degree `8`, and
   `W(d)/d²` is already falling.
2. The record two-block binary sides have quadratic symplectic rank `N - 1` or
   `N`. The open wall is not explained by rank at most `2`.
3. Direct sum, product, and summed-block recursion each leave an explicit
   common zero.
4. A multi-slice union fails on the diagonal because the slice polynomial does
   not vanish at the adjacent weight.
5. A concatenation product of matching-vector families fails because two
   nonzero residues mod `6` can add to `0`.
6. Off-orbit insertion enlarges one finite slice and does not change the
   covering constant `λ`.

## Replay

```bash
gcc -O3 -march=native -o experiments/wave52c/core experiments/wave52c/core.c
python3 experiments/wave52c/run_wave52c.py
python3 scripts/verify_wave52c.py
```

The verifier prints `VERIFIED` and `TAMPER_REJECTED`. It reads
`data/wave52c/*.json` and does not import the search scripts. For every stored
weak-OR witness with `N ≤ 16` it checks all `2^N - 1` nonzero points. Longer
symmetric witnesses are checked on every weight, which is equivalent because
those polynomials depend only on the weight. Block witnesses are checked on
every point of the weight box. Each witness is then altered in one stored
entry, and the altered witness must fail.
