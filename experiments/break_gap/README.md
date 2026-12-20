# Dec 20: swing at the mod-6 weak-OR gap — exact computations

Branch `claude/break-the-gap`.

Status: computational only (C/Python, exact). Nothing here is in Lean.
**No result here breaks either side of the `Ω(log N)` vs `O(√N)` gap.**
What follows is a set of verified finite facts and the obstructions found.

Throughout, a pair `(q, b)` has `q` over F₂ and `b` over F₃, both multilinear with
zero constant term. The pair is valid on `N` points iff
`q(x) = 0 ⇒ b(x) ≠ 0` for all `x ≠ 0`. Here `b` is sign-switching:
`b(x) ∈ {1, 2}` on `Z(q) \ 0`.

## 1. Baselines: the symmetric ceiling (exact)

**Symmetric maxima.** `sym_max.py` and `symdeg.c` do an exact search over symmetric `q` and `b`.

| `deg q = deg b = d` | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| symmetric max N | 5 | 8 | **27** | 36 | 53 | 62 |

**The d = 3 pair.** `q = e₁+e₂+e₃` with `b = 2e₂+e₃` is valid at N = 27.
* `verify_sym.c` evaluates `e₁, e₂, e₃` along a Gray code over all 2²⁷ points and finds 0 violations.
* At N = 28 the only violation is `1²⁸`.
* So "`2d(d+1) − 1 = 23` is the block ceiling at d = 3" is not the right threshold; the bar is 27.

**N ≤ 27 for this q.** The user's 7 × 4-block argument closes `q = e₁+e₂+e₃` at N ≤ 27 for every `b`:
1. On unions of the 7 blocks, `1 − b²` would be `δ₀` on F₂⁷.
2. That needs degree 7, but `1 − b²` has degree at most 6.

My symmetric-dual test (`symdual.py`) is strictly weaker: it only kills N ≥ 40.

**Asymmetric degrees.** Symmetric max against the period-block cap `P₂(dq)·(2db+1) − 1`, where `P₂(dq)` is the least power of 2 above `dq`:

| (deg q, deg b) | (1,2) | (2,2) | (3,3) | (3,4) | (7,3) | (7,4) | (7,6) | (15,8) |
|---|---|---|---|---|---|---|---|---|
| symmetric max | 5 | 8 | 27 | 31 | 55 | **63** | 71 | 143 |
| period-block cap (symmetric q, any b) | 9 | 19 | 27 | 35 | 55 | **71** | 103 | 271 |

* Symmetric pairs meet the cap exactly when `deg b ∈ {1, 3}`.
* At `deg b = 2` they gain nothing over `deg b = 1`.
* Since the cap is `O(dq·db)`, "symmetric q + any b" can only improve constants, never the `d²` exponent.

## 2. Non-symmetric pairs do beat symmetric ones at small degree

| setting | symmetric max | non-symmetric found | upper bound | witness / tool |
|---|---|---|---|---|
| d = 2 | 8 | **10** | 14 (`quadratic_origin`) | `q = OR(par_A, par_B)`, \|A\|=\|B\|=5, `b = w_A + w_B + 2C(w_A,2) + 2C(w_B,2)`; 0/1023 violations (`d2_n10_witness.py`) |
| (deg q, deg b) = (1, 2) | 5 | **7** (exact max) | 7 | `signedgraphA.c`; see `m6_cut_closed.md` |

**d = 2, N ≥ 11.** No witness found.
* Cyclic `b` with fully general `q` (F₂ linear solve, `bfirst.c`): UNSAT at N = 11 to 14.
* Same method with 10+1, 9+2, 11+1 and 10+2 cycles: UNSAT.
* Diagonal Z₅ on 5+5+1 and Z₆ on 6+6 (4.8M `b` each): exhaustively UNSAT.
* At N = 12, eight sampled quadratic `q` (e₂, e₁+e₂, bent, OR of two parities, triangle sum, three random) have F₃ origin degree 5 to 6 (`origdeg.py`).
* `deg b = 2` needs origin degree ≤ 4. So all evidence points to `N_max(2) = 10`, but there is no proof.

**M = 6 graph cuts: N_max = 7.** The open window {8, 9} in `dec19_w2_cut_bounds.md` is closed by exact search (`m6_cut_closed.md`).

## 3. d = 3, N = 28: b-first CEGAR (`cegar3.c`)

**Method.**
* For a fixed `b`, compute all 2²⁸ values with an F₃ subset-sum transform.
* Solve `q = 1` on `Z(b) \ 0` over all 3,682 monomials of degree ≤ 3, using F₂ RREF.
* Evaluate `q` everywhere with a bitsliced F₂ transform, feed violators back, and repeat.
* The search is exact for any fixed `b`. Calibration: it finds `q` for `2e₂+e₃` at N = 27.

**Key obstruction (holds for every q).**
* Restricting `q` (degree ≤ 3) to any **linear** 4-dim subspace keeps degree ≤ 3, so `Σ_V q = 0`.
* Hence `Z(b) ∪ {0}` must not contain any 4-dim linear subspace. Coordinate block cubes are only a special case.
* For `b = 2e₂+e₃` (zero exactly at weights ≡ 0, 1, 5 mod 9), take `{1}`, `A`, `B`, `C` with `A, B, C` disjoint 9-sets.
* The 15 nonzero sums have weights in {1, 9, 10, 18, 19, 27, 28}, all zeros of `b`, so this subspace kills it at N = 28.

**Unperturbed b.**
* `Z(b)` alone has full rank 3,682, so it forces `q`.
* That forced `q` violates **exactly 1 point**, presumably `1²⁸`. So the exact minimum violation count is 1.

**Perturbations, all INCONSISTENT (no degree-3 q exists for that b).**

| family | runs | rank at contradiction |
|---|---|---|
| single monomial `x₀`, `x₀x₁`, `x₀x₁x₂` (coef 1, 2) | 6 | 2,076–3,682 |
| all 26 symmetric perturbations on a 3-set | 26 | 800–3,682 |
| zero-twin circulant `Σ x_i x_{i+s}`, s ∈ {1,2,3,5,9,13} (coef 1, 2) | 12 | 852–1,468 |
| zero-twin cubic circulant `Σ x_i x_{i+1} x_{i+s}`, s ∈ {2,3,5} (coef 1, 2) | 6 | 796–824 |
| two-distance circulants | 3 | 1,412 |
| random sparse, twin-free, `b(1²⁸) ≠ 0`, 28 / 56 / 112 terms | 9 | 917–1,452 |
| 8-block (4⁴3⁴) block-dependent e₁/e₂ | 4 | 1,578–2,065 |

* Zero density stays between 0.30 and 0.36. None of these perturbations thins `Z(b)`.
* Contradictions appear after about 1,000 of roughly 45M constraints. That points to many short dual certificates, so the 2e₂+e₃ neighbourhood is **rigid**.
* A valid N = 28 pair would need `b` whose zero set has no punctured 4-dim linear subspace, at density far below 1/3, or very special structure. Nothing local to the symmetric optimum has that.

## 4. (7, 4) and M = 24 codes (target N ≥ 64 > symmetric 63)

**Codes give (7, 4) pairs.** A 4-local code mod 24 yields a `(deg q, deg b) = (7, 4)` pair: `q` reads weight mod 8, and `b = wt mod 3` is sign-switching.

**Symmetric q, 2-block b.** With `q = [|x| ≢ 0 mod 8]` and 2-block `b` of degree 4 at N = 64, all 32 splits are exhaustively UNSAT (`fixq_blocks.c`).

**Symmetric q, 3-block b.** Of the 3-block splits, 41 are UNSAT and 9 undecided at a 2·10⁸-node limit. The sweep was stopped before covering every split.

**Circulant banded codes.** `circ.c` uses an exact transfer-matrix DP over (window, weight mod M), checked against brute force.
* Annealing could not reach 0 bad sets even at N = 20.
* There is a Davenport-type cap for window-L circulants: 24 well-separated singletons sum to 0 mod 24, so N < 24L.

## 5. What this says about the gap

* **Upper side.** Every structured family tried here caps out at `O(dq·db)`: symmetric, block, period-q with any `b`, circulant, and local perturbations of the optimum. The new F₂ obstruction (no punctured 4-dim, or generally (dq+1)-dim, linear subspace inside `Z(b)`) is the F₂ dual of the user's F₃ block-cube argument. Together they pin both zero sets.
* **Lower side.** No progress. Turning the "dense `Z(b)` contains a (dq+1)-dim subspace" heuristic into a theorem needs a density–subspace (Ramsey/Szemerédi-type) bound. In F₂^N such bounds only handle constant dimension, while `dq ~ log N` is exactly the hard regime.

## Follow-up: norm-form b

See `norm_forms.md`.
* Linear-inner norm forms `b = N_m(Hx)` cap at `N ≤ 5d`: 10, 15, 20 at d = 2, 3, 4, all attained.
* The reason: `ker(H) ∩ {0,1}^N` is closed under disjoint union, so disjoint zero-sum column sets stack into block cubes.
* Quadratic-inner `N₂(Q₁, Q₂)` at d = 4, N = 37 is killed by explicit 5-dim block cubes.

## Files
`sym_max.py`, `symdeg.c`, `verify_sym.c`, `symdual.py`, `blocksearch.c`, `bfirst.c`, `gens.py`,
`origdeg.py`, `bdfs.c`, `signedgraph(A).c`, `quadquad.c`, `fixq_blocks.c`, `circ.c`,
`circ_check.py`, `cegar3.c`, `pert_scan.sh`, `zt_scan.py`, `d2_n10_witness.py`,
`cpsat_pair.py` (plain CP-SAT; did not solve d = 2, N = 10 in 10 min). Logs are in `runs/`.

## Follow-up: coupled (q, b) probe at d = 2 — see `coupled_probe.md`
Subspace-free quadratic b are common at N ≤ 7 and reachable by annealing at N = 8, but q almost never exists
(N = 8: 0/60).  Certified minimum odd circuits: weight 12 = two 3-flats sharing a line (dominant; all 60 at N = 8),
14 = two 3-flats sharing a point, 16 = Δ of three 3-flats, and one weight-20 RM(4,7)\RM(3,7) codeword that is a Δ of
four but not three 3-flats.  Block-cube relaxation at N = 11 undecided (annealing best 3 triples; CEGAR stopped).

## Follow-up: rank dichotomy at d = 2 — see `rank_dichotomy_d2.md`
Every b that is a function of ≤ 3 F₃-linear forms (all b with Boolean rank r_min ≤ 2) has N ≤ 10, exhaustively; m = 4 reaches 10,
no 11 found (time-limited).  High rank does not kill at small N: valid b with r_min = 7 exist at N = 9, but every valid b found at
N = 10 has m_min ≤ 3.  The Gowers-U³ second-moment kill cannot fire below N = 13 for any b and fires for random b only at N = 16,
so the analytic high-rank half does not meet the low-rank cap; at degree d the U^{d+1} route needs N ≳ d·2^{d+1} (≈ 40 at d = 3).

## Follow-up: m = 4 closed and the N = 9 → 10 cliff — see `d2_m4_and_cliff.md`
All 7 GL(4,3) classes of m = 4 zero sets are exhaustive (symmetry-reduced orderly generation): N_max = 10, so every b
with r_min ≤ 3 has N ≤ 10, and all 26,932 valid N = 10 orbit representatives collapse to m_min ≤ 3; a valid N = 11 b needs
m_min ≥ 5.  All 1,062,882 extensions of the 18 high-rank valid N = 9 pairs die to a weight-8 dual codeword (a punctured
3-subspace through the new variable; ≥ 378 of them each), with full RM(2,10) spanning.
