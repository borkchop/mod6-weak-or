# d = 4, N = 37: sparse quartic hypergraph b over F₃ + exact F₂ q-feasibility annealing

Status: exact finite computation and bounded heuristics in C++, outside Lean.
**N = 37 was not broken.** No b examined at N = 37 was even consistent with its 4,000-row seed
active set, so no candidate reached the CEGAR or exhaustive-scan stage. The engine is calibrated:
it recovers and exactly verifies the symmetric d = 3, N = 27 pair and the symmetric d = 4 pairs
at every N = 20..36. The annealer working from random sparse starts finds verified non-symmetric
witnesses only up to **N = 16**.

One exact by-product, independent of q, explains most of the plateau: the
**(d+1)-set lemma** below. A typical sparse b at N = 37 violates it on about 80% of all 5-sets.

## Engine ([`hyperq.cpp`](hyperq.cpp))

* **q side, exact F₂ algebra.** For fixed b, the condition is the linear system
  `Σ_{S ⊆ x, 1 ≤ |S| ≤ 4} q_S = 1` for every x ∈ Z(b) \ {0}.
  * Columns are monomial orbits of an **odd-order** permutation group G.
  * If b is G-invariant this loses nothing. If q is valid, so is every g·q, and the sum of the
    |G| translates (an odd number) is a valid G-invariant q.
  * Groups implemented:
    * `none`: 74,518 columns at N = 37.
    * `cyc` = C₃₇: 2,014 columns.
    * `cyc3` = C₃₇ ⋊ C₃: 688 columns.
    * `cyc9` = C₃₇ ⋊ C₉: 230 columns.
    * `cycmM`: an M-cycle on x₀..x_{M−1} with the other variables fixed. Columns: 2,132 for
      M = 35, 2,276 for M = 33.
* **Solver.** An incremental bit-packed echelon basis with an RHS bit.
  * Each inconsistent row is dropped and counted. Its row combination is tracked, which yields
    an explicit **dual certificate**: an odd set of active points whose rows sum to zero.
  * Certificate weight = number of active rows (orbit representatives) in the certificate.
* **Scoring a candidate b.** The active set is
  * every orbit representative of weight ≤ 4 in Z(b), followed by
  * uniform random zeros of b (half from uniform x, half from uniform weight), up to
    M = 4,000 rows, processed by weight.

  The score is the number of dropped rows. Annealing uses common random numbers: within a
  restart, every candidate filters the same stream of candidate points.
  * If there are **0 drops**, CEGAR runs. It solves for q, samples random 2¹⁶-point subcubes,
    and feeds counterexamples back as rows.
  * When a round finds **0 sampled violations**, it runs the **exhaustive scan of all 2^N − 1
    nonzero points** and feeds any exact counterexample straight back into the F₂ active set.
* **Subcube evaluator / exhaustive scan.**
  * For each outer assignment u of N − 20 variables, restrict q and b to the inner 20 variables
    (via `pext`), then apply the Möbius/zeta transform. For b this is done bit-sliced over F₃
    (two bit-planes, 12 boolean ops per add).
  * AVX-512 auto-vectorised: **2³⁶ points in 7.7–8.2 s, 2²⁷ in 0.01 s**, on 4 threads.
* **Annealer.** Multi-start, 4 threads.
  * Moves: ±1 coefficient flips, hyperedge swaps within a degree, term toggles of degree 1–4,
    and single-vertex moves of an edge.
  * The average degree of the 4-uniform part is held in a hard window (default 6–10).
  * b(0) = 0 by construction.
  * Interchangeable core: ≤ 4 in every N = 37 run (≤ 1 for C₃₇). The threshold was ≤ 27.
* **Optional exact filter `fiveset=1`.** The (d+1)-set lemma below, used as a lexicographic
  first score.

Independent checks:
* `selftest`: subcube evaluator and orbit-row parity against direct evaluation, 0 mismatches.
* [`verify_small.py`](verify_small.py): a separate numpy zeta-transform verifier for N ≤ 28.
* A deliberately corrupted N = 27 pair gives **9,291,833** violations in both the C++ scanner
  and numpy.

## The (d+1)-set lemma (exact, holds for every q)

> If a weak-OR pair has deg q ≤ d over F₂, then **every (d+1)-set S of variables contains the
> support of some monomial of b**.

*Proof.* Suppose no monomial of b lies inside S. Then b ≡ 0 on the subcube {x : supp x ⊆ S}
(this is the unique multilinear representation restricted to S). So q = 1 on its 2^{d+1} − 1
nonzero points and q(0) = 0, which gives Σ_{x ⊆ S} q(x) = 1. But that sum is the
x^S-coefficient of q, and it is 0 when deg q ≤ d. ∎

These are exactly the minimum-weight dual certificates of the unrestricted system: 2⁵ = 32
points with the origin, the minimum distance of RM(32, 37) = RM(4, 37)^⊥. In every unrestricted
annealing run at N = 12..16, the smallest certificate found had **exactly 31 active rows**.

Consequences:
* A sparse 4-uniform hypergraph cannot cover 5-sets by itself:
  * a quartic edge covers only 33 of the C(37,5) = 435,897 five-sets, a cubic edge 561,
    a quadratic edge 6,545 and a linear term 58,905;
  * using only quartic edges takes ≥ 13,209 of them, i.e. average degree ≥ 1,428.
* A valid b therefore needs a near-full linear support (≥ 33 linear terms leaves no 5-set
  uncovered), or a quadratic graph with independence number ≤ 4. The latter needs at least the
  Turán number t(37, 4) complement = 153 edges, average degree ≥ 8.3. A degree-8 circulant is
  not enough.
* The best b of the free-mode N = 37 run (|b| = 86, degree profile [1, 2, 6, 77]) leaves
  **360,230 / 435,897** five-sets uncovered. It is dead for every q, not just for the
  C₃₇-invariant q basis used to score it. Its file was later overwritten by another run, but
  the count was taken before that.
* The lemma is not the only obstruction. The best b of the 33-cycle run
  ([`runs/main37/best_b_cycm33.txt`](runs/main37/best_b_cycm33.txt); degree profile
  [33, 132, 132, 99]) has U = 0 through its linear orbit, and still has 38.7% of its dependent
  rows inconsistent.
* The verified N = 14 and N = 16 annealer outputs and the symmetric b₀ leave **0** uncovered.

The check costs 11,781 orbit representatives × 30 lookups under C₃₇, which is microseconds.
[`fiveset.py`](fiveset.py) is an independent Python implementation.

## 1. Calibration ladder (hard 60 s cap per test)

### Engine recovers known pairs (seeded symmetric b, exact group reduction, exhaustive verification)

Log: [`runs/calib_d4_seeded.txt`](runs/calib_d4_seeded.txt).

| case | b (coefficients on e₁..e_d) | result | wall |
|:--|:--|:--|--:|
| d = 3, N = 27 (C₂₇) | (0,1,2) and (0,2,1) | **WITNESS**, exact 2²⁷ scan; numpy: 0 / 134,217,727 | 0.02 s (numpy 8.4 s) |
| d = 3, N = 27 | (0,1,1), (0,1,0) and all 18 b with e₁ ≠ 0 | INFEASIBLE (seed set) | 0.01 s |
| d = 4, N = 20..36 (C_N or C_{N−1}) | (0,1,1,1) = e₂+e₃+e₄ | **WITNESS** at every N, exact 2^N scan | 0.02 s (N=20) … 8.46 s (N=36) |
| d = 4, N = 37 | (0,1,1,1) | INFEASIBLE: 227 drops / 4,000 rows, min certificate 971 rows | 0.23 s |

* Numpy cross-check: VERIFIED at N = 20, 24 and 28 ([`runs/calib_numpy_crosscheck.txt`](runs/calib_numpy_crosscheck.txt)).
* `hyperq verify` re-scans the dumped N = 36 pair (|q| = 66,711, |b| = 66,675) in 7.7 s with
  0 violations.
* The pair files for N ≥ 20 are not committed, because they regenerate in seconds with
  `./hyperq solve N 4 group=cyc sym=0,1,1,1 out=...`.

### Annealer from random sparse starts (avg. quartic degree 6–10, 60 s per run, 4 threads)

| N | C_N-invariant b (exact q basis) | free b, unrestricted q (exact, `none`) |
|--:|:--|:--|
| 10 | **WITNESS** 0.0 s | **WITNESS** 0.2 s |
| 12 | **WITNESS** 2.0 s (also 11.4 s, 14.7 s) | best 378 drops |
| 13 | best 196 (U-first: 244) | best 484 |
| 14 | best 23 (U-first: **2**) | best 408 |
| 15 | best 369 (U-first: 51) | best 291 |
| 16 | **WITNESS** 18.8 s (C₁₅ + 1 fixed) | best 93 |
| 17 | C₁₅: best 29 (U-first: 17) | – |
| 18 | best 258; C₁₅: 59 | – |
| 20 | best 992; C₁₅: 182 | – |
| 21, 22, 24, 25, 27, 28 | 978 (U-first: 838), 971, 920, 909, 856, 806 (near the random baseline) | – |

Witnesses: `runs/anneal_cal/`, `runs/ladder/`. All are independently VERIFIED by `verify_small.py`.

**Highest N verified for the annealer from random sparse starts: N = 16.** For the engine
itself, seeded with b₀, it is N = 36.

The N = 16 witness is instructive. It is invariant under C₁₅ with x₁₅ fixed. b has the full
linear orbit 2·Σ_{i<15} xᵢ, quadratic and cubic orbits through x₁₅, and the short C₅-type
triangle orbit {i, i+5, i+10}. Its q has only 71 monomials. It satisfies the (d+1)-set lemma
through its linear part. It is not a "sparse random hypergraph".

## 2. Main target, d = 4, N = 37 (hard 600 s cap per run, 4 threads)

`drops/(rows−rank)` is the fraction of dependent active rows that are inconsistent. It is
≈ 0.5 for random b and must be 0 for a valid pair.

| run | q columns | evals | restarts | best drops | median | best / median drops/(rows−rank) | min cert (rows) |
|:--|--:|--:|--:|--:|--:|:--|--:|
| C₃₇, avgdeg 6 window 6–8 (effectively 8) | 2,014 | 13,919 | 43 | 775 | 848 | 0.390 / 0.427 | 11 |
| C₃₇, avgdeg 8 | 2,014 | 14,212 | 41 | 781 | 843 | 0.393 / 0.424 | 11 |
| C₃₇, avgdeg 10 window 8–10 | 2,014 | 13,560 | 2,913* | 785 | 1,020 | 0.395 / 0.514 | 11 |
| C₃₇ ⋊ C₃, deg 12–16 | 688 | 24,427 | 88 | 1,375 | 1,429 | 0.415 / 0.432 | 9 |
| free b, q restricted to C₃₇ (lossy) | 2,014 | 18,435 | 44 | 815 | 902 | 0.410 / 0.455 | 11 |
| 35-cycle + 2 fixed | 2,132 | 13,746 | 39 | 740 | 784 | 0.396 / 0.420 | 11 |
| 33-cycle + 4 fixed | 2,276 | 13,006 | 38 | 668 | 717 | 0.387 / 0.416 | 9 |
| **U-first** (`fiveset=1`) C₃₇, deg 8 | 2,014 | 15,259 | 46 | 769 | 829 | 0.387 / 0.415 | **915** |
| **U-first** 35-cycle + 2 fixed | 2,132 | 14,637 | 37 | 719 | 764 | 0.385 / 0.409 | **975** |
| **U-first** free b, lossy C₃₇ q, 4 linear terms | 2,014 | 49,046 | 43 | 817 | 852 | 0.411 / 0.429 | **921** |

In the U-first runs, 45/46, 37/37 and 42/43 restarts ended with U = 0. Logs:
[`runs/main37/`](runs/main37), [`runs/main37_U/`](runs/main37_U), [`runs/run_all.log`](runs/run_all.log),
[`runs/run_followup.log`](runs/run_followup.log), [`runs/run_final.log`](runs/run_final.log).

\* Under C₃₇ a quartic orbit has 37 edges, so the average degree comes only in multiples of 4.
With a window of 8–10, restarts that began at degree 12 could not move into the window and were
recycled. The effective search was at degree 8.

* **Seed-consistent b (0 drops) at N = 37: none, in any run.** So no candidate reached CEGAR and
  no exhaustive 2³⁷ scan was triggered. The exact-scan path itself is exercised in calibration
  (8 s at 2³⁶, about 16 s expected at 2³⁷).
* **Dual-certificate plateau at N = 37.** About 38.5–41% of dependent rows stay inconsistent at
  the best b, against 50% for random b.
  * Without the U filter, the smallest certificates found are 9–11 orbit rows. These are
    (d+1)-set-lemma certificates: uncovered 5-sets. In the unrestricted basis the same
    certificate has exactly 31 points, the theoretical minimum.
  * Once U = 0 is enforced, the smallest certificate found jumps to **915–997 orbit rows**
    (median 936–997). This is the same scale as the symmetric b₀ at N = 37 (971 rows, 227 drops).
  * So after the trivial 5-set obstruction is removed, the remaining refutations are global and
    heavy, but they are plentiful: hundreds of independent certificates in every 4,000-row
    sample.

### Timings of the unrestricted 74,518-column RREF at N = 37 ([`runs/main37/bench_unrestricted.txt`](runs/main37/bench_unrestricted.txt))

* Row cost grows linearly with rank (W = 1,165 words per row). Measured times: 4,096 rows in
  1.5 s, 16,384 in 26.1 s, 30,319 in 120 s.
* Extrapolating quadratically, reaching full rank 74,518 takes about **9 min single-threaded per
  b**, and random points show **no** inconsistency before the system exceeds full rank. The
  unrestricted system is therefore unusable as an inner annealing step at N = 37. It was used
  only for calibration (N ≤ 16), where it is exact.
* The C₃₇ basis processes **54,368 rows/s**. On 3.26 M random zeros of a random sparse b,
  1,628,034 of 3,259,391 dependent rows are inconsistent, which is **49.95%**: the F₂
  right-hand side is a fair coin.

## Verdict

* **N = 37 was not broken.**
* Highest N verified from random sparse starts: **16**. Highest N verified by the engine:
  **36** (seeded symmetric b₀).
* At N = 37 the dual-certificate plateau sits at about 0.39 inconsistent dependent rows, against
  0.50 random and 0 needed. The smallest certificate weight plateaus at about 920–1,000 orbit
  rows once the 5-set lemma is satisfied.
* No b was consistent with its seed set.
* Structural reason: by the (d+1)-set lemma, "sparse" is only possible through a dense linear
  part or a Turán-dense quadratic part. The successful small-N witnesses use exactly that, and
  they come from composite cycles with short sub-orbits, not from random hypergraphs.

## Reproduce

```bash
g++ -O3 -march=native -pthread -o hyperq hyperq.cpp
./hyperq selftest 37 4 group=cyc
./hyperq solve 36 4 group=cyc sym=0,1,1,1 out=pair36.txt && ./hyperq verify 36 4 pair=pair36.txt
./run_all.sh; ./run_followup.sh; ./run_final.sh       # ladders + N = 37 runs (logs under runs/)
python3 summarize.py runs/main37/*.txt runs/main37_U/*.txt
```
