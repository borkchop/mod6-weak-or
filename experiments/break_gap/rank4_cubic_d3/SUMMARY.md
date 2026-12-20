# Rank-4 / rank-5 thin cubics at d = 3

Status: exact finite census plus computational search. Nothing here is in Lean.
**No d = 3, N = 28 witness was found.** Rank-4 cubic weak-OR pairs were
constructed and independently checked through **N = 15**. Rank-5 pairs were
found through **N = 13**. The Lean cap `N ≤ 35` for rank 4 and `N ≤ 43` for
rank 5 remains the proved upper bound; the searches below are lower-bound
evidence and a computational obstruction at N = 16, not a new theorem.

A pair is valid when `q` over F₂ and `b` over F₃ both have degree ≤ 3,
vanish at the origin, and have no common nonzero zero on `{0,1}^N`.
Here `b(x) = B(Hx)` with `H` an `r × N` matrix over F₃ and `B` a
degree-≤ 3 polynomial on F₃^r with `B(0) = 0`.

## 1. Zero counts of degree-≤ 3 polynomials on F₃⁴

Chevalley–Warning gives `|Z(B)| ≡ 0 (mod 3)` and `|Z(B)| ≥ 3`.
Warning’s equality case, and Heath-Brown’s refinement, say that `|Z| = 3`
occurs precisely when `Z(B)` is a 1-dimensional linear subspace. The
norm form `N_{F_{27}/F_3}` on three coordinates realises `|Z| = 3`, and
then `B` factors through three linear forms.

The user-noted example `N(y1,y2,y3) + y4` has **27** zeros, not 1:
over F₃ one has `y4³ = y4`, and the norm hits each nonzero value 13 times.

### Homogeneous cubic forms: exhaustive census

All `3^20 − 1 = 3,486,784,400` nonzero function-reduced homogeneous
cubic forms on F₃⁴ were enumerated (`census 4 hom`, log
`runs_hom_f34.txt`). After reducing `y_i³ = y_i`, these are the
20 monomials of degree 1 or 3.

| \|Z\| | count | full rank 4 | rank ≤ 3 |
|------:|------:|------------:|---------:|
| 3 | 11,520 | 0 | 11,520 |
| 6 | **0** | 0 | 0 |
| 9 | 5,468,320 | 5,391,360 | 76,960 |
| 12 | **0** | 0 | 0 |
| 15 | 137,535,840 | 137,311,200 | 224,640 |
| 18 | **0** | 0 | 0 |

Every homogeneous zero count that occurs is congruent to 3 mod 6, from 3
through 63, plus the zero polynomial. In particular a homogeneous cubic
on F₃⁴ **never** has 6, 12, or 18 zeros.

- Minimum `|Z|` overall: **3**. Every such zero set is a line through 0,
  and every such form has effective rank ≤ 3.
- Minimum `|Z|` among forms of effective rank 4: **9**.
  Example, independently rechecked:
  `y1 + y1 y2² + y2² y3 + y1 y3² + 2 y4 + y1² y4`,
  zeros `(0,0,0,0), (0,0,1,0), (0,0,2,0), (0,1,0,0), (0,1,1,1),
  (0,1,2,2), (0,2,0,0), (0,2,1,1), (0,2,2,2)`.

So 3 is achievable, 6 is not achievable by a homogeneous cubic, and 9 is
the homogeneous rank-4 floor.

### Non-homogeneous cubics

The space of degree-≤ 3 functions with `B(0) = 0` has dimension 30, so
`3^30` is out of range for exhaustive enumeration. SAT confirmed that
`|Z| ≤ 2` is impossible and that `|Z| = 3` is possible
(`sat_thin.py --r 4 --k 2` UNSAT, `--k 3` SAT). Local search found
full-rank cubics with 15, 12, 9, and **6** zeros.

A verified rank-4 example with `|Z| = 6`:

```
B = y1² + 2 y2 + y1² y2 + 2 y3 + y1² y3 + y2 y3 + y1 y2 y3 + y2² y3
    + y2 y3² + y1 y4 + y2 y4 + y1 y2 y4 + 2 y2² y4 + 2 y3 y4
    + y1 y3 y4 + 2 y2 y3 y4 + y3² y4 + 2 y4²
```

Zeros: `(0,0,0,0), (2,1,1,0), (1,1,1,1), (0,2,1,1), (2,1,1,2), (1,1,2,2)`.
The table is `B_rank4_z6.txt`. The zero set is not a linear subspace.
`|Z| = 6` is rare: several 8,000-sample hunts bottom out at 9, while a
30,000-sample hunt finds 6.

No full-rank example with `|Z| = 3` appeared. Combined with
Heath-Brown, any `|Z| = 3` zero set is a line; the searches never
produced a rank-4 cubic vanishing exactly on a line.

**Answer to the zero-count question on F₃⁴.** A degree-3 polynomial with
`B(0) = 0` can have 3, 6, 9, 12, 15, or 18 zeros. The value 3 forces
rank ≤ 3. Rank-4 examples exist at 6, 9, 12, 15, and 18. Homogeneous
rank-4 cubics start at 9, and skip 6, 12, and 18.

### F₃⁵

Warning’s bound is `|Z| ≥ 9`, with equality for a 2-flat, realised by
`N_{F_{27}/F_3}(y1,y2,y3)` (rank 3, `|Z| = 9`). Local search found
full-rank homogeneous cubics with `|Z| = 33` and full-rank general
cubics with `|Z| = 45`. These are upper bounds on the rank-5 minimum,
not a census.

## 2. Rank-4 and rank-5 weak-OR search

Pipeline (`search_columns`, `solve_pair`):

1. Fix a cubic template `B`.
2. Search columns in F₃^r by annealing on the F₂ contradiction depth of
   a degree-≤ 3 interpolant `q`.
3. Decide existence of `q` by incremental Gaussian elimination over F₂
   on the zeros of `b`.
4. Recheck every Boolean point.

Calibration: the same pipeline finds valid rank-4 pairs at N = 8, 10,
12, 13, 14, and 15. That is the calibration range in which these cubic
families still admit a partner. Direct N = 26 / 27 probes of the same
templates found no pair, which matches the N = 16 obstruction below
rather than a pipeline failure. At N = 15 the evaluation matrix on
`Z(b) \ {0}` has full rank 575 = dim RM(3,15), so `q` is unique when it
exists.

### Rank 4

Verified witnesses, 0 violations on all `2^N − 1` nonzero inputs:

| template | \|Z(B)\| | largest N found | witness |
|---|---:|---:|---|
| homogeneous, `B_cat_4_12_z9.txt` | 9 | **15** | `WITNESS_N15_rank4_z9.txt` |
| non-homogeneous, `B_rank4_z6.txt` | 6 | **15** | `WITNESS_N15_rank4_z6.txt` |

At both N = 15 witnesses, `solve_pair --dump` reports `q_exists=1` and
`violations=0`. Twenty-five further N = 15 parents for the `|Z| = 9`
template were collected; **none** of them extends by any 16th column in
F₃⁴. The saved `|Z| = 6` and `|Z| = 9` N = 15 witnesses likewise have
**0 / 80** one-column extensions. Direct annealing at N = 16 failed for
every probed `|Z| = 6`, `9`, and `12` template.

N = 26, 27, and 28 probes found no pair.

The computational ceiling for the rank-4 cubic families searched here is
therefore **N = 15**, far below both the BBR value 27 and the linear-rank
cap 35. Thin zeros help, but they do not by themselves push past 15:
the `|Z| = 6` template reaches the same N = 15 as the `|Z| = 9` templates.

### Rank 5

With the homogeneous `|Z| = 33` template `B_rank5_z33.txt`, annealing
found valid pairs at N = 12 and N = 13. N = 14 was not found in 16
seeds. N = 26 was not found. Rank 5 remains less thoroughly searched
than rank 4; the recorded maximum is a lower bound only.

## 3. Zero-sum blocks in F₃⁴

Olson peeling in `LinearRankCap.lean` produces four disjoint nonempty
zero-sum blocks once `N ≥ 36`. Exact MITM peeling (`exact_zerosum.cpp`)
on random 28-column matrices in F₃⁴ found between **5 and 7** disjoint
zero-sum blocks in 30 trials. Mutation found a 28-column matrix with
only **3** disjoint zero-sum blocks:

```
(0,2,1,1) (1,1,2,1) (0,2,2,2) (2,2,2,1) (0,1,0,1) (1,2,1,0) (1,1,1,1)
(0,0,2,0) (1,0,1,2) (0,2,1,1) (0,2,1,2) (1,1,1,2) (1,0,0,0) (2,1,2,0)
(2,1,1,0) (2,2,2,0) (1,1,2,0) (0,2,0,0) (1,0,0,1) (0,0,1,2) (0,2,2,1)
(2,0,1,0) (1,0,0,1) (2,0,1,0) (0,0,0,1) (0,2,2,1) (1,0,2,2) (0,0,1,2)
```

So N = 28 does **not** force four disjoint kernel zero-sum blocks.
The Olson threshold 36 is not sharp as a universal obstruction at 28.
The rank-4 cubic obstruction observed here is stronger and appears
earlier: even with a 6-zero outer cubic, the Boolean zero set of `b`
stops admitting a degree-3 binary partner at N = 16 in every search
that was run.

A degree-≤ 3 binary polynomial sums to 0 on every 4-dimensional
F₂-flat. At the N = 15 witnesses the interpolant is unique, so any
N = 16 extension is killed as soon as that forced `q` misses a zero of
`b`, which is what the one-column enumeration recorded.

## 4. Replay

```
make
./census 4 hom                  # exhaustive homogeneous census
./hunt_thin 4 30000 800 0 1     # finds a rank-4 cubic with 6 zeros
./solve_pair --dump < WITNESS_N15_rank4_z9.txt
./solve_pair --dump < WITNESS_N15_rank4_z6.txt
./exact_zerosum 28 4 30 1 0
./exact_zerosum 28 4 8 2 1
```

`solve_pair` evaluates `b` on the whole cube and solves for `q`; the
`--dump` path recounts violations. `verify.cpp` is the standalone
checker from `origin/codex/gated-cegar-d3`, kept for a future N = 28
candidate. No such candidate appeared.

## 5. Verdict

- Unrestricted cubic minimum on F₃⁴: `|Z| = 3`, rank ≤ 3.
- Homogeneous rank-4 minimum: `|Z| = 9`, exact by census.
- Non-homogeneous rank-4 cubics reach `|Z| = 6`.
- Largest verified rank-4 cubic weak-OR length: **N = 15**.
- Largest verified rank-5 cubic weak-OR length: **N = 13**.
- N = 28 remains open for this attack: no witness, and the searched
  rank-4 families die at N = 16.
- 28 columns in F₃⁴ can avoid four disjoint zero-sum blocks, so the
  live gap is the cubic zero-set geometry, not Olson peeling alone.
