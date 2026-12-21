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
| e1+e4 | 14 | 2 | all 5 = 2K+1 | 2.5 | TB-tight, **verified** (block certificates, all shifts) |
| e1+e4+e5 | 14 | 2 | all 5 = 2K+1 | 2.5 | TB-tight, **verified** (block certificates, all shifts) |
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

## Coupled square constraint `s₃` on the tight instances

`s₃(Z)` is the least F₃-degree of an `F` with `F(0) = 0` and `F(x) ∈ {±1}` on `Z \ {0}`,
so that `1 − F² = δ₀` on `Z`. It always satisfies `s₃ ≥ ⌈o₃/2⌉`.

All certificates come from `scripts/verify_s3_tight.py` ([logs](data/s3/)).

* **Origin degrees:** block-invariant separators and duals, searched on blocks of
  sizes 8, 2 and 1. No binomial coefficient of those sizes is divisible by 3,
  so averaging is invertible over F₃. Every certificate is expanded and checked
  on the full cube.
* **`F` witnesses:** checked on the full cube, plus two rigid tampers that must
  be rejected:
  - `F + 1` (breaks `F(0) = 0`);
  - adding to `Z` a point where `F` vanishes.
* **Single-coefficient edits:** some survive. The survivors are themselves valid
  witnesses, because the sign condition is not rigid.

| q | N | o₃(Z(q)) | ⌈o₃/2⌉ | s₃(Z(q)) | min over **all** N shift weights of o₃(Z(Q_a)) | 4·s₃+1 | s₃ of reducing derivatives |
|---|---|---|---|---|---|---|---|
| e1+e2+e3 | 7 | 1 | 1 | **1** (F = e1) | 3 = 2K+1 | 5 | 2 (exact at weights 2, 5) |
| e1+e4+e5 | 9 | 1 | 1 | **1** | 3 = 2K+1 | 5 | ≥ 2 |
| e1+e2+e3 | 11 | 2 | 1 | **1** (F = e1) | **5 = 4s₃+1** | 5 | **3 exactly = 2s₃+1** (weights 1, 2, 3, 6, 10, 11) |
| e1+e4 | 11 | 2 | 1 | **1** | **5 = 4s₃+1** | 5 | 3 exactly (weights 3, 8) |
| e1+e4 | 14 | 2 | 1 | **1** | **5 = 4s₃+1** | 5 | 3 exactly (weight 3) |
| e1+e4+e5 | 14 | 2 | 1 | **1** | **5 = 4s₃+1** | 5 | 3 exactly (weights 3, 6, 12) |
| e1+e2+e3 | 14 | 3 | 2 | in [2, 3] | 6 = 2K | 9–13 | ≥ 3 |

At e1+e2+e3, N = 14 no symmetric degree-2 `F` exists: weight 12 kills both `e1` and
`e2` mod 3. A nonsymmetric local search stalls near 1,200 zeros out of 4,095
points, which suggests `s₃ = 3` but proves nothing. Exact SAT for `s₃ ≤ s` (`s3_sat.py`) is impractical even at N = 7, because mod-3
non-vanishing constraints are parity-like.

**Gap test.** On every TB-tight instance with K = 2, `s₃ = o₃/2` exactly. The
sign constraint costs nothing: `F = c·e1` (weight mod 3) is already a tight square
root of the separator. At K = 1, `s₃ = 1 > o₃/2` only because degrees are integers.

**Coupled descent.**

* For any shift `a` with `q(a) = 1`, each `x ∈ Z(Q_a)` has exactly one of `x, x+a`
  in `Z`. At that one point `F² = 1` with a free sign, and nothing is known at the
  other.
* So the only vanishing available from `F` at the pair is through `1 − F²`. The
  resulting product `(1−F(x)²)(1−F(x+a)²)(1−x_i)` is TB's `P(x)P(x+a)(1−x_i)`
  with degree `4s+1`.
* For `q(a) = 0`, the difference `F(x)² − F(x+a)²` vanishes on
  `Z ∩ (Z+a) \ {0, a}`, which is a **subset** of `Z(D_a q)`. On the other part,
  `Z^c ∩ (Z^c+a)`, both values of `F` are unconstrained.
* Origin-degree lower bounds pass only from subsets to supersets. A separator of
  the intersection says nothing about `Z(D_a q)`, a zero set of degree `d−1`.
* The weight-one form `F(x) − F(x+e_i) = (1−2x_i)∂_iF` (degree `s−1`) is a
  special case of the same: it only sees the equal-sign pairs inside `Z ∩ (Z+e_i)`.
* The measurement closes the question on these instances. **Every** shift
  (reducing or not, `q(a) = 0` or 1) has `o₃(Z(Q_a)) ≥ 4·s₃(Z(q)) + 1`,
  certified. No separator of any derivative zero set beats `4s+1`, so neither
  `F(x) ± F(x+a)`, a combination over several shifts, nor anything else built
  from `F` can.
* In `F`-terms the descent goes from `s = 1` to `s' = 3 = 2s+1` exactly. Here
  `s ≥ (s'−1)/2` holds with equality, and so does the pair-TB `o₃(Z(Q_a)) ≤ 4s+1`.

**Verdict.** At K ≤ 2 the coupled `F ∈ {±1}` constraint hits the same tight wall
as `q`-alone. These are exactly extremal polynomials, since `o₃ = 1` is ruled out
at these N by the exact census. On them the descent factor is `2s+1` in `F`-degree
and `4s+1` in separator degree. Any `< 2` lever would have to use shifts that are
not derivatives, several reductions at once, or an additive constant that only
pays off at larger K.
