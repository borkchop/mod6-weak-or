# Wave 46 — exact origin degrees and the per-step descent factor

Target: a lower bound `o₃(Z(q)) ≥ N/α^d` with `α < 2` for every binary `q` of
degree `d` with `q(0) = 0`. This would give `N ≤ 2d·α^d` for weak-OR pairs. All
known routes lose a factor of 2 per degree, because the derivative step
`active_shift_reduction` turns a degree-`K` separator of `Z(q)` into a
degree-`(2K+1)` separator of `Z(Q_a)` on reducing shifts.
Here `Q_a(x) = q(x+a)+q(x)+q(a)`.

This wave measures that step exactly on small instances.

## Definitions

* `K = o₃(Z(q))`: the least degree of a ternary `P` with `P(0) = 1` and
  `P = 0` on `Z(q) \ {0}`.
* **Reducing shift** `a`: some degree-`K` separator has `P(a) ≠ 0`. This holds
  exactly when the degree-`K` monomial row of `a` is outside the span of the
  rows of `Z(q) \ {0}`.
* **Descent factor** `α(q) = min over reducing a of o₃(Z(Q_a)) / K`.
  `active_shift_reduction` gives `o₃(Z(Q_a)) ≤ 2K+1`, so `α(q) ≤ 2 + 1/K`.
  A descent lemma with factor `α* < 2` would need `α(q) ≤ α*` on every `q`
  that attains the minimum `K` for its `(N, d)`.
* **TB-tight**: every reducing shift has `o₃(Z(Q_a)) = 2K+1`.

## Tools

* `o3.c` is the exact engine.
  - **F₃ side:** bit-sliced rows, sparse RREF elimination and a cutting-plane
    loop. The loop extracts the particular separator, evaluates it on the
    whole cube with a zeta transform, and inserts only the violated zeros.
  - **F₂ side:** an engine for binary origin degrees. It runs the dual search
    over ternary `P` (`min K ≤ k` iff some degree-`k` `P` has binary origin
    degree `o₂(supp P) ≤ d`).
  - `o3 self` checks the engine against brute force (exhaustive for N ≤ 4) and
    against an independent dense elimination: 34,406 sets, 0 disagreements.
* `qgen.py` builds block-symmetric ANFs from census digit strings.
* `summarize.py` produces the per-`(N, d)` minimum and the descent data of the
  minimizers.
* `scripts/verify_origin_degree.py` is an independent numpy certificate check.
  It builds an explicit separator for the upper bound and an explicit dual `y`
  on `Z` for the lower bound (`y(0) = 1`, superset sums vanishing through
  degree `K−1`), then tamper-tests both.
* `scripts/verify_descent_tight.py` independently certifies `K`. It then
  decides which shifts are reducing (solving with `P(a) = 1` and with
  `P(a) = 2`) and certifies `o₃(Z(Q_a)) = 2K+1` on each. As a tamper test, the
  claim `2K` must fail.
* `scripts/verify_k1_census.py` is an independent F₂ recomputation of the
  exact `k = 1` census.

## Results

### Exact `k = 1` thresholds (all `N ≤ 16`)

Up to permutation, every degree-≤1 separator is `1 + Σ cᵢxᵢ` with class sizes
`(n0, n1, n2)`. The census therefore covers every polynomial `q`. `D(N)` is
the least binary degree of a `q` with `o₃(Z(q)) = 1`
([data](data/k1_census.tsv); independently rechecked for N = 6..10):

| N | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| D(N) | 3 | 3 | 4 | 5 | 6 | 6 | 6 | 7 | 7 | 7 | 8 |

The largest `N` with `o₃ = 1` is 7, 8, 9, 12, 15 for `d = 3, 4, 5, 6, 7`.
Kernel-one allows `2d+1` = 7, 9, 11, 13, 15. It is attained at `d = 3` and
`d = 7`.

### Symmetric families (`q = Σ_{j∈J} e_j`, every J with `deg = d`, `d = 3, 4, 5`, `N ≤ 15`)

Shifts are tested one per weight, which is exact for symmetric `q`. There are
240 polynomials ([raw](data/symmetric_d345_N6_15.tsv),
[summary](data/symmetric_summary.tsv)). Kernel-one has no violation. Each row
below is a family minimizer whose `K` is globally exact, because the `k = 1`
census rules out `K = 1` there:

| q | N | K | reducing-shift `o₃(Z(Q_a))` | α(q) | status |
|---|---|---|---|---|---|
| e1+e2+e3 | 7 | 1 | all 3 = 2K+1 | 3.0 | TB-tight |
| e1+e4+e5 | 9 | 1 | all 3 = 2K+1 | 3.0 | TB-tight |
| e1+e2+e3 | 11 | 2 | all 5 = 2K+1 (weights 3,6,9) | 2.5 | TB-tight, **independently verified** |
| e1+e4 | 11 | 2 | all 5 = 2K+1 | 2.5 | TB-tight, **independently verified** |
| e1+e4 | 14 | 2 | all 5 = 2K+1 | 2.5 | TB-tight |
| e1+e4+e5 | 14 | 2 | all 5 = 2K+1 | 2.5 | TB-tight |
| e1+e2+e3 | 12–15 | 3 | all 6 = 2K | 2.0 | `K = 3` exact at N = 15 by `cubic_fano` |
| e1+e2+e3 | 16 | 4 | min 7 | 1.75 | |

The doc's recorded value at N = 27 is a weight-one reducing shift with
`o₃ = 9`, against `K ≤ 6`, so `α ≤ 1.5`.

The nonsymmetric `k = 1` witnesses behave the same way: `α = 3` (TB-tight) at
N = 7, d = 3, and `α = 2` at N = 8, d = 4 and N = 9, d = 5. An α-maximizing
local search at N = 8, d = 3 ran 61,725 evaluations and never exceeded
`α = 2`. It rediscovered e1+e2+e3 ([log](data/alpha_search.log)).

### Triangle pattern on the TB-tight instance (e1+e2+e3, N = 11, all 682 reducing shifts)

* For every reducing `a`, the complement set `{Q_a = 1} ∪ {0}` has origin
  degree exactly 6, which is the erased-face floor `N − 1 − 2K`. So
  `o₃(Z(Q_a)) + o₃(complement) = 11 = N`, with equality.
* In all 24,640 triangles `(a, b, a+b)` of reducing shifts, the three
  complement degrees sum to exactly 18.

The quadratic proof needs that sum to be at most about `N + 3/2`
(`T_{a+b} = T_a △ T_b`), here 12.5. At degree 3 the cocycle
`Q_{a+b}(x) = Q_a(x) + Q_b(x+a) + const` gives no such slack.

## What this says

1. A single-shift descent cannot improve on `2K+1` uniformly. Exactly extremal
   polynomials exist (`K = 1, 2`) on which **every** reducing shift costs
   `2K+1`. So "`2K+1 → 2K`" and any multiplicative `α < 2` without an additive
   constant are false. A lemma `o₃(Z(Q_a)) ≤ αK + β` with `β ≥ 1` stays open,
   and data at `K ≤ 4` cannot separate it from `α = 2`.
2. Along the symmetric cubic, the observed factor falls:
   2.5 (K = 2), 2.0 (K = 3), 1.75 (K = 4), ≤ 1.5 (K ≤ 6 at N = 27). This
   matches derivatives near the quadratic floor `N/3` against `K ≈ N/4`,
   which would give `α → 4/3`. It is a trend over four values of `K`, not a
   proof.
3. The naive triangle generalization fails, as the triangle section shows.

## Correction to `ActiveShiftGap.md`

The doc claimed a counterexample to "`2K+1 → 2K`": e1+e2+e3 on 8 bits, a
weight-one shift with `P(a) = 1` and `o₃(Z(Q_a)) = 5`. That shift is not
reducing. Every degree-2 separator vanishes at weight 1 (and at weight 7),
which two independent eliminations confirm. The genuine reducing shifts there
(weights 2, 3, 5, 6) all have `o₃(Z(Q_a)) = 4 = 2K`. The statement itself
("`2K` is not always achievable") is still true. The N = 11 instance above is a
verified witness for it.

## Reproduce

```sh
gcc -O3 -march=native -o o3 experiments/wave46_origin/o3.c -lm
./o3 self
./o3 p1 12                                   # exact k=1 census at N=12
./o3 eval 11 3 $(python3 experiments/wave46_origin/qgen.py 11 1 2 3) --full
python3 scripts/verify_origin_degree.py
python3 scripts/verify_descent_tight.py 11 2 1,2,3
python3 scripts/verify_k1_census.py 10
```
