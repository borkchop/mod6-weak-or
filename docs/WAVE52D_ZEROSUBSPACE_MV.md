# Wave 52D: small zero subspaces and non-slice matching vectors

## Verdict

No verified construction in this wave has weak-OR degree `o(√N)`, matching-vector
exponent `c > 1/2`, or a matching-vector exponent above the repository value
`c = 0.475`.

The finite thresholds stay where they were. No degree-2 binary polynomial at
`N = 11` was paired with a degree-2 ternary polynomial. No degree-3 binary
polynomial at `N = 14`, `15`, or `16` was paired with a degree-2 ternary
polynomial. The symmetric degree-3 pair covers `N = 27` and fails at `N = 28`
on exactly one point; a coefficient repair of that pair did not remove the
escape.

The best verified weak-OR pair stored by this wave is the known squares control
`(d, s, N) = (2, 2, 10)`. Its binary side has maximum linear zero subspace of
dimension `6`.

No Lean module is added.

## Setting

A weak-OR pair on `N` Boolean variables is a binary polynomial `h` and a ternary
polynomial `F`, both zero at the origin, such that every nonzero input is
nonzero for `h` or for `F`. The zero-subspace dimension of `h` is the largest
`k` such that some `k`-dimensional linear subspace lies in `{x : h(x) = 0}`.

Wave 52C recorded that the standing record pairs already have high quadratic
symplectic rank, and that the squares pair at `N = 10` still has a
6-dimensional zero subspace. This wave treats that dimension as the filter and
asks whether a binary side with a smaller zero subspace admits a ternary
partner past the standing lengths.

Every quadratic over `F₂` vanishes on a linear subspace of dimension at least
`N/2 - 1`. At `N = 10` and `N = 11` that floor is `4`. A target of dimension
`2` or `3` is therefore impossible for a quadratic once `N ≥ 8`.

A linear zero subspace of dimension `k` does **not** by itself forbid a
degree-`s` ternary partner with `k > 2s`. The squares control is the
counterexample: its zero subspace has dimension `6`, and a degree-2 partner
exists. The reason the naive degree count fails is that restriction to a
linear subspace of `{0,1}^N` can raise the `F₃` degree of a Boolean function.
The counting bound `2^k ≤ Σ_{j ≤ 2s} C(N, j)` remains valid, and it is weaker.

## Lane 1: zero-subspace measurements and covers

Exact zero-subspace dimension was computed by reduced row-echelon enumeration
with pruning. A cover of a fixed binary zero set by a ternary polynomial of
degree at most `s` was decided by a SAT encoding of the prefix evaluation of
`F`, except where the call timed out.

### Quadratic samples

| `N` | samples | proved floor | minimum observed dimension | maximum observed dimension | below floor |
|---:|---:|---:|---:|---:|---:|
| 10 | 24 | 4 | 4 | 6 | 0 |
| 11 | 36 | 4 | 5 | 7 | 0 |
| 12 | 16 | 5 | 5 | 6 | 0 |

A further 120 random quadratics at `N = 11`, and a 400-step annealer, also
stopped at dimension `5`. No sampled quadratic at `N = 11` reached the floor
`4`. Every quadratic at `N = 10` or `N = 11` whose dimension was at most one
above the floor, and whose cover call finished, was UNSAT for a degree-2
ternary partner. The squares control is the exception already known at
`N = 10`: dimension `6`, and the SAT cover returned a partner with zero
escapes.

Matching quadratics and trace forms `Tr(x^e)` on `F_{2^k}`, padded by unused
coordinates, had larger zero subspaces than the random samples. The matching
form had dimension `5` at `N = 10` and dimension `6` at `N = 11` and `N = 12`.
The padded trace forms had dimension at least `7`. None of those degree-2
partners existed in the finished SAT calls.

### Cubics and quartics

| Candidate | `N` | degree | zero-subspace dimension | exact | degree-2 cover |
|---|---:|---:|---:|---|---|
| elementary cubic `e₃` | 12 | 3 | 11 | yes | counting obstruction |
| elementary cubic `e₃` | 14 | 3 | 13 | yes | counting obstruction |
| elementary cubic `e₃` | 16 | 3 | 15 | yes | counting obstruction |
| three-block product | 12 | 3 | 11 | yes | counting obstruction |
| Maiorana–McFarland cubic | 12 | 3 | 8 | yes | UNSAT |
| Maiorana–McFarland cubic | 14 | 3 | 10 | yes | UNSAT |
| Maiorana–McFarland cubic | 16 | 3 | 11 | yes | UNSAT |
| elementary quartic `e₄` | 12 | 4 | 4 | yes | UNSAT |
| elementary quartic `e₄` | 14 | 4 | 4 | yes | UNSAT |
| random cubic | 12 | 3 | 5 | yes | UNSAT |
| random cubic | 14 | 3 | 6 | lower bound | UNSAT |
| random cubic | 16 | 3 | 6 | lower bound | UNSAT |

The counting obstruction means `2^{zdim}` already exceeds `Σ_{j ≤ 4} C(N, j)`,
so no degree-2 ternary partner can exist. Where the dimension is marked as a
lower bound, the existence test for the next dimension did not finish inside
the time limit.

Degree-3 ternary covers of the small-zero-subspace candidates at `N = 12` and
of `e₄` at `N = 14` timed out. Those cells are undecided, not UNSAT.

### Coverability gap

On the `N = 10` sample, the `F₃` origin degree of `Z(h)` was computed through
degree `5`. Every sampled polynomial with origin degree `5`, or with origin
degree greater than `5`, had no degree-2 cover. Origin degree greater than
`2s = 4` is a null certificate: `1 - F²` would otherwise be an origin
separator of degree at most `4`.

The squares control has zero-subspace dimension `6` and origin degree `4`, and
it does have a degree-2 partner. Zero-subspace dimension and coverability
therefore do not move together. In this sample the origin degree separated the
uncoverable random polynomials from the squares control, while the
zero-subspace dimension did not.

| `N` | zero-subspace dimension | cover by degree 2 | origin degree |
|---:|---:|---|---|
| 10 | 4 | UNSAT | 5 |
| 10 | 5 | UNSAT | 5, or greater than 5 |
| 10 | 6 | UNSAT | greater than 5 |
| 10, squares control | 6 | SAT | 4 |

### Length `28`

The stored symmetric pair is
`g = 1 + e₁ + e₂ + e₃` over `F₂` and `F = e₂ + 2 e₃` over `F₃`.
A full-cube check found `0` common zeros at `N = 27` and exactly `1` common
zero at `N = 28`, namely the all-ones point, where `g = 1` and `F = 0`.
A 448-step coefficient repair of that pair never reduced the escape count
below `1`.

The elementary cubic `e₃` on `16` coordinates has `49,152` zeros and a greedy
zero-subspace of dimension at least `10`. Extending `e₃` by one unused
coordinate to `N = 28` leaves `201,334,784` zeros. That zero set was not
covered in this wave.

## Lane 2: non-slice matching vectors

A `Z/6Z` matching-vector family is a list of pairs `(u_i, v_i)` with
`⟨u_i, v_i⟩ ≡ 0 (mod 6)` and `⟨u_i, v_j⟩ ≢ 0 (mod 6)` for `i ≠ j`.

### Containment obstruction

The single-slice construction sets the inner product equal to a function
`P` of the intersection size. A diagonal pair of weight `w` requires
`P(w) = 0`. If the family contains two sets of weights `w₁ < w₂` and the
smaller set is contained in the larger, the off-diagonal intersection is
`w₁`, so the same value `P(w₁)` must be nonzero. The two requirements
conflict.

This is the same diagonal failure Wave 52C met when it tried to union weights
`w` and `w - 1`. It applies to every pair of distinct weights, not only to
adjacent weights, as soon as the universe is large enough to realize the
containment. An antichain avoids containment, but the largest antichain is
already a single middle slice, so that restriction does not enlarge the
family.

All `28` pairs of distinct weights in `{1, …, 8}` are blocked by this
conflict. Single-slice zero patterns remain available and stay inside the
Grolmusz–DGY pipeline, whose covering constant satisfies `c = λ/4` and, on
the checked symmetric boxes, `λ < 2`.

### Direct non-slice families

Greedy families were built with coordinates in `Z/6Z`, in `{0,1}`, and in
`{0,1,2,3}`, together with a mixed-residue CRT sampler and a concatenation
with two correction coordinates. Every stored family passed the independent
inner-product check. The sizes are finite and small.

| Construction | dimension | verified size |
|---|---:|---:|
| greedy, alphabet `{0,1}` | 12 | 24 |
| greedy, full `Z/6Z` | 8 | 18 |
| greedy, alphabet `{0,1}` | 10 | 21 |
| CRT mixed residues | 10 | 16 |
| concatenation repair | 14 | 6 |

The standing repository sizes are much larger, including `124` in dimension
`6` and `1,211` in dimension `12`. The finite statistic
`ln(M) ln(ln m) / (ln m)²` on these small families is not an estimate of the
asymptotic exponent. No family in this lane has a size formula that beats
`c = 0.475` or crosses `1/2`.

Raw characteristic vectors of one slice are not a matching family: the
diagonal inner product is the weight, and distinct sets can have intersection
divisible by `6`.

## Best verified parameters

| Target | Best verified value in this wave | Comparison |
|---|---|---|
| weak-OR pair stored here | `(d, s, N) = (2, 2, 10)` | the squares control; zero-subspace dimension `6` |
| quadratic zero-subspace floor | dimension `4` at `N = 10` | matches `N/2 - 1` |
| smallest cubic or quartic dimension recorded exactly | dimension `4` for `e₄` at `N = 12` and `N = 14` | degree-2 cover UNSAT; degree-3 cover undecided |
| `N = 11`, `d = 2`, `s = 2` | no pair | `M(2,2) ≥ 10` is unchanged |
| `N = 14..16`, `d = 3`, `s = 2` | no pair | `M(3,2) = 13` is unchanged |
| `N = 28`, `d = 3`, `s = 3` | no pair | `W(3) = 27` is unchanged |
| matching-vector exponent | `c = 0.475` remains the asymptotic record | this wave does not exceed `0.475` and does not cross `1/2` |
| finite non-slice family stored here | `M = 24` in dimension `12` | far below the standing finite records |

## Exact obstructions

1. Every quadratic vanishes on a subspace of dimension at least `N/2 - 1`, so
   a quadratic cannot have zero-subspace dimension `2` or `3` for `N ≥ 8`.
2. Zero-subspace dimension `6` is compatible with a degree-2 partner, as the
   squares control shows. Dimension alone is not a coverability certificate.
3. On the `N = 10` sample, origin degree greater than `4` certified the
   absence of a degree-2 cover. The squares zero set has origin degree `4`.
4. The sampled and annealed quadratics at `N = 11` had zero-subspace dimension
   at least `5`, and the finished cover calls were UNSAT.
5. The cubics and quartics tested at `N = 12..16` had no degree-2 partner
   whenever the SAT call finished. Several degree-3 partner calls timed out.
6. The symmetric degree-3 pair fails at `N = 28` on the single all-ones point.
7. A multi-weight Johnson family whose inner product depends only on
   intersection size is blocked by containment.
8. The non-slice greedy, CRT, and concatenation families verified here are
   linear-sized in the tested dimensions and do not determine an exponent
   above `0.475`.

## Replay

```bash
python3 experiments/wave52d/run_wave52d.py
python3 experiments/wave52d/supplement.py
python3 experiments/wave52d/anneal_n11.py
gcc -O3 -march=native -o experiments/wave52d/n28repair experiments/wave52d/n28repair.c
./experiments/wave52d/n28repair 2 180000
python3 scripts/verify_wave52d.py
```

The first pass writes `data/wave52d/lane1_summary.json` and
`data/wave52d/lane2_summary.json`. The supplement writes the stored weak-OR
witness. The verifier reads `data/wave52d/lane1_witnesses.json` and
`data/wave52d/mv_families.json`. It recomputes every Boolean point of the
weak-OR witness, recomputes the zero-subspace dimension, and recomputes every
inner product of the matching-vector families. It does not import the search
modules. Each witness is then altered, and the altered witness must fail.

The verifier printed `VERIFIED` and `TAMPER_REJECTED`.
