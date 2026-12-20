# Rank dichotomy at d = 2: low-rank exact caps vs. high-rank pseudorandomness

Status: exact computations (C/Python), each script run under 60 s. Nothing here is in Lean. **d = 2 is not closed.**

**Verdict.**
* The low-rank half is exact and tight. Every b that is a function of at most 3 F₃-linear forms has N ≤ 10. That covers every b with r_min ≤ 2.
* The high-rank half does not exist as a rank statement at these sizes:
  * Valid b with near-generic rank exist at N = 8 (r_min = 6) and N = 9 (r_min = 7).
  * The only rank-free analytic kill (Gowers U³) provably needs N ≥ 13 (at δ ≈ 1/3), and certifies random b only from N = 16. That is above the known cap of 14.
* The halves **meet empirically at N = 10 but not provably**. At N = 10, every valid b found by any method has m_min ≤ 3. That is exactly the class the low-rank half caps at 10.

## Which rank? (correction to the setup)

On {0,1}^N we have x_i² = x_i. So b = xᵀSx + ℓ·x, where S has the off-diagonal entries of b and a **free diagonal** D. Three ranks are in play:
* `r_B` = rank of the polar form b(x+y) − b(x) − b(y). This is the zero-diagonal case D = 0.
* `r_min` = min over D of rank(S + D).
* `m_min` = min over D of rank [S + D ; c − D]. This is the least number of F₃-linear forms that b is a function of, so b = G(Hx) with H of size m_min × N.

`r_B` is the wrong statistic. For the N = 10 witness w_A² + w_B²:
* `r_B` = 10 (full),
* `r_min` = `m_min` = 2.

The low-rank cap depends only on m = m_min ≤ r_min + 1. Olson (Lean, `NormFormCap`) peels deg q + 1 = 3 disjoint zero-sums from ker H. That gives N ≤ 3(2m+1) − 1 = 6m + 2 ≤ 6r + 8, **not** (r+2)(2r+3). Using the sharp multi-zero-sum constant D₃(C₃^m) = 2m + 7 instead gives N ≤ 2m + 6.

## 1. Low-rank half: exact N_max for b = G(Hx)

Validity depends only on the zero set Z(G) ⊆ F₃^m.
* `rd_classify.py` lists all zero sets of quadratics with G(0) = 0, modulo GL(m, 3), dropping translation-invariant ones. That gives 2, 6 and 6 classes for m = 1, 2, 3.
* `rd_lowrank.c` runs an exact DFS over column multisets of H. Validity is closed under deleting a column, and for each node it does an exact F₂ check that e₀ ∉ span of the RM(2, N) evaluations on Z(b)\0.
* Sanity check: the m = 2 anisotropic class reproduces `kerq.c` exactly (3,384 valid multisets at N = 9 and 1,200 at N = 10).

| m | classes (type of G; \|Z(G)\|) | exact N_max per class | Lean Olson cap 6m+2 | sharp 2m+6 |
|---|---|---|---|---|
| 1 | linear y (1); y(y+2) (2) | **8**, 4 | 8 | 8 |
| 2 | y₁²+y₂ (3); anisotropic Q (1); shifted Q: 2, 4, 5, 5 pts | 9; **10** (w_A²+w_B²); 9, 8, 8, 8 | 14 | 10 |
| 3 | rank-2 Q + y₃, two classes (9, 9); rank-3 shifted (6, 9, 9, 12) | 10, 10; 10, 9, 10, 9 — **all exhaustive, ≤ 10** | 20 | 12 |
| 4 | rank-3 Q + y₄ (two classes); rank-4 shifted (8 representatives) | ≥ 10 for 8 of the 10, ≥ 8 for 2; **no 11** in about 55M DFS nodes (14 time-limited runs of 40 s) | 26 | 14 |

In terms of r = r_min, with N*(r) = max N over valid b with r_min ≤ r:

| r | N*(r) | how |
|---|---|---|
| 0 | 8 | exact (linear b, Davenport-sharp) |
| 1 | 9 | exact |
| 2 | **10** | exact; all of m ≤ 3 |
| 3 | 10 if ℓ ∈ rowspace(S) (m = 3, exact); 10 ≤ N* ≤ 14 if m = 4 | open |
| 4 | 10 ≤ N* ≤ 14 | open (Lean Olson ≤ 32) |

* Kernel zero-sums are sharp only where Z(G) = {0} is possible, i.e. m ≤ 2. An anisotropic ternary quadratic does not exist over F₃ (Chevalley–Warning).
* For m = 3 the larger zero set Z(G) gives obstructions beyond ker H, and the exact cap is 10 < 12.
* The extremal H is always "8 copies of one column + 2 more". The norm-form witness has binary rows (1_A, 1_B).

## 2. High-rank half

Tool: `rd_highrank.c`. It computes r_B, r_min, m_min, |Z|, the F₂-rank of the RM(2, N) evaluation matrix on Z(b)\0 (with κ = dim RM(2, N) − rank), whether q exists, the cube bias |E ω^b|, and the norm ‖1_Z − δ‖_{U³(F₂^N)}.

**Random b: dead at every rank, because Z(b)\0 interpolates RM(2, N).** Over 300 samples at each of N = 8, 9, 10 and 11, κ = 0 and no q exists, 1,200 of 1,200.

| N | r_min of random b (count) | κ = 0 | q exists |
|---|---|---|---|
| 8 | 3:1, 4:29, 5:261, 6:9 | 300/300 | 0 |
| 9 | 5:45, 6:255 | 300/300 | 0 |
| 10 | 5:3, 6:117, 7:180 | 300/300 | 0 |
| 11 | 6:5, 7:224, 8:71 | 300/300 | 0 |

The generic r_min is about N − √(2N), because the free diagonal lowers the rank.

**Valid b of high rank exist up to N = 9.** Found by `exhaust`, which tries all 3ⁿ one-variable extensions of valid parents, and by `grow`. Each witness was rechecked by `rd_verify.py` (independent F₂ solve plus brute force over 2^N points, 0 violations):
* N = 8: `c=22111111 m=1202120220200010000002202000`, with r_min = 6 and κ = 1. Further found b have r_min 5–6.
* N = 9: `c=112121111 m=220200100002000011022202001000220002`, with r_min = m_min = 7 and κ = 1. This is above the typical r_min of a random b at N = 9.

So "rank ≥ r₀ ⇒ dead" is false for every r₀ at N ≤ 9.

**N = 10 is where high rank disappears.**
* All 18 valid N = 9 parents with r_min 5–7 were extended in all 3¹⁰ ways (1,062,882 extensions). **None is valid.**
* Every valid N = 10 b found has r_min ≤ 3 and m_min ≤ 3. That includes the exhaustive m ≤ 3 list (10,428 multisets) and 1,800 samples from the m = 4 DFS (all of which collapse to m_min ≤ 3). See `runs/rd_valid10_ranks.txt`.
* Example: an r_min = 3 witness, `c=2222111111 m=100111111001111111111111111111000000000000000`, has κ = 3 and is verified.

**Analytic route (second moment / F₂-Fourier).** Suppose q is valid. Then #(Z(q) ∩ Z(b)) = 1, and E(−1)^q ≥ −1/2 because Z(q) ≥ 2^{N−2}. Together these give δ/2 − ‖g‖_{U³} ≤ 2^{1−N}, with g = 1_{Z(b)} − δ. So ‖g‖_{U³} < δ/2 − 2^{1−N} certifies that no q exists.
* Floor: ‖g‖_{U³}⁸ ≥ 2^{−N}(E g²)⁴, from the h₁ = 0 terms. So ‖g‖_{U³} ≥ 2^{−N/8}·√(δ(1−δ)), and the test **cannot fire for N ≤ 12, for any b**.
* Random b:

| N | 8 | 10 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|
| U³ | 0.32 | 0.265 | 0.222 | 0.203 | 0.187 | 0.172 | **0.158** |
| threshold δ/2 − 2^{1−N} | 0.17 | 0.17 | 0.165 | 0.165 | 0.166 | 0.166 | 0.166 |

The empirical fit is U³⁸ ≈ 0.024·2^{−N}, dominated by degenerate configurations. The first certified kill of a random b is at N = 16.
* Valid b sit far above the threshold: 0.34 against 0.15 at N = 8 and 9, and 0.22 against 0.057 for the N = 10 witness.
* Cube bias is not 3^{−r/2}. On F₃^N the bias of a quadratic is exactly 3^{−r/2}, but on {0,1}^N it sits at the random floor for random b. The valid N = 9 b with r_min = 7 has bias 0.070, where 3^{−7/2} = 0.021.

## 3. The gap at d = 2

| | N |
|---|---|
| low-rank exact cap (m ≤ 3, i.e. r_min ≤ 2) | **10** |
| empirical "high rank dies" point (no valid b with m_min ≥ 4) | 10 |
| known general cap (`quadratic_origin`) | 14 |
| U³ certificate possible at all (rigorous floor) | ≥ 13 |
| U³ certificate for random b | 16 |

The two halves only meet through finite algebra (κ, i.e. whether e₀ lies in the span), not through rank or analytic bounds. The analytic window [13, 16] lies entirely above the existing cap of 14 and the conjectured N_max of 10.

**A concrete non-SAT route to close d = 2.**
* (a) Finish m = 4 exhaustively. This needs orderly generation under the stabilizer of Z(G) in GL(4, 3); the plain DFS is about 100× too slow for 60 s.
* (b) Prove that a valid b at N = 10 has m_min ≤ 3. All 12k examples satisfy this.
* Deleting a variable lowers m_min by at most 2, and validity is deletion-closed. So (b) would force any valid b at N = 11 to have m_min ≤ 5, a finite F₃^5 column problem.
* (a) together with an exhaustive m = 5 search at N = 11 would then give N_max(2) = 10.

## 4. Lifting the high-rank half to d = 3

* **The U^{d+1} route is exponential in d.** The same floor gives ‖g‖_{U^{d+1}} ≥ 2^{−N/2^{d+1}}·√(δ(1−δ)). The kill threshold is δ(1 + min E(−1)^q) = δ·2^{1−d}. So the route needs N > 2^{d+1}(d − 1 + ½·log₂((1−δ)/δ)):
  * d = 2: 12.
  * **d = 3: about 40**, while the frontier is N = 28.

  It therefore cannot beat N ≤ 2^{O(d)}, the shape of the existing Ω(log N) bound.
* **Bias-to-rank is the wrong bridge.** Cubic bias-to-partition-rank over F₃^N (polynomial or quasi-linear bounds are known) controls bias on F₃^N. Our zero sets live on {0,1}^N, which is not a subgroup. At d = 2 the cube bias already decouples from rank.
* The relevant rank is "rank modulo the Boolean ideal (x_i² − x_i)", the analogue of r_min/m_min. No bias-to-rank theorem on the cube is known for it.
* **What the high-rank half at d = 3 would have to be:** an algebraic interpolation statement. Z(b)\0 should span RM(3, N)* (κ = 0), or at least put e₀ in its span, for every cubic b of Boolean partition rank ≥ r₀ once N ≥ N₀.
* At d = 2 this kind of statement is false for N ≤ 9 at every rank, and empirically true at N = 10 with r₀ = 3. So the d = 3 analogue should be expected to be sharp and finite, not asymptotic.

## Files
* `rd_classify.py`, `rd_classes_m4.py`: zero-set classes.
* `rd_lowrank.c`: exact DFS. `DUMP=n` prints the valid multisets of size n.
* `rd_gh2b.py`: converts (G, H) to b coefficients.
* `rd_highrank.c`, with modes `rand`, `exhaust`, `grow`, `stdin`, `eval`, `NORANK`.
* `rd_verify.py`: independent F₂ solve plus brute-force check.
* `rd_qfirst.c`: simulated annealing over b for a fixed q. Negative: it does not even recover the known N = 10 b for q = OR(par_A, par_B).
* `rd_tab.py`: summarizes the `rand` runs.
* Logs are `runs/rd_*`.
