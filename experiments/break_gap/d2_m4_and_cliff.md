# d = 2: the m = 4 low-rank classes closed exhaustively, and the N = 9 → 10 high-rank cliff

Status: exact computations (C/Python). No single process ran longer than 60 s. Nothing here is in Lean. Builds on `rank_dichotomy_d2.md`.

**Verdict.**
1. Every b that is a function of **at most 4** F₃-linear forms has N ≤ 10. This covers every b with r_min ≤ 3. It is exhaustive over all 7 GL(4, 3) classes of zero sets, with symmetry-reduced orderly generation.
2. At N = 10, every valid b with m_min ≤ 4 in fact has m_min ≤ 3. None of the 26,932 orbit representatives has true m_min = 4.
3. The high-rank cliff is the **smallest possible certificate**:
   * 18 valid high-rank parents at N = 9 (r_min 5, 6, 7) have 1,062,882 one-variable extensions in total.
   * Every one of them contains a weight-8 RM(2, 10)-dual codeword through the new variable: a punctured 3-dim linear subspace inside Z(b').
   * Each extension has 378 to 689 such subspaces at minimum, and about 2,150 on average.
   * The evaluation matrix also always has full rank (κ₁₀ = 0).

## 1. m = 4 exhaustive (`rd_lowrank.c` with symmetry, `rd_m4_driver.py`)

**Symmetry.** For A ∈ GL(m, 3) with A(Z(G)) = Z(G), the column multiset AH gives the same Z(b), and hence the same validity.
* `rd_f3sym.h` computes Stab(Z(G)) by choosing a basis inside Z and mapping it into Z.
* `rd_lowrank` keeps a node only if its sorted column tuple is the lex-minimum of its images. Prefixes of lex-min sorted tuples are lex-min, so every orbit is generated exactly once (orderly generation).

**Checks.**
* For every m = 2 and m = 3 class, the orbit-weighted totals Σ |Stab|/|Aut| reproduce the old plain multiset counts **exactly at every N**. For example, class 1629 gives 5,584 at N = 10, now in 3.3 s instead of 21.5 s.
* The split driver with a 0.3 s budget reproduces the m = 3 totals.

**Class completeness (`rd_m4classes.c`).**
* The 3¹⁴ quadratics on F₃⁴ have 2,389,105 distinct zero sets. Of these, 2,040,714 need m_eff = 4.
* The 10 earlier representatives reduce to **7 non-isomorphic classes**, and Σ |GL(4,3)|/|Stab| = 2,040,714 exactly. So the list is complete and irredundant.
* A3_eps2, B4_eps1_Qs2 and B4_eps2_Qs1 were duplicates of other classes. Each class has a unique G up to scalar (`runs/d2m4_G_reps.txt`).

**Splitting.** The driver runs subtree jobs (`PREFIX=…`) with a 40 s CPU budget. If a job runs out of budget, it is replaced by its canonical children (`CHILDREN=1`, carrying orbit weights). This took 1,064 jobs, and the longest finished job used 39.5 s of CPU.

| class (`runs/d2m4_classes.txt`) | \|Z(G)\| | \|Stab\| | **N_max** | orbits / multisets at N = 10 | canonical nodes |
|---|---|---|---|---|---|
| A3 (rank-3 Q + y₄) | 27 | 48 | **10** | 755 / 31,584 | 8.6 M |
| B4_eps1_Qs0_s0000 | 33 | 2304 | **10** | 76 / 21,600 | 51 k |
| B4_eps1_Qs1_s0001 | 24 | 48 | **10** | 2,421 / 88,584 | 16.0 M |
| B4_eps1_Qs0_s0111 | 33 | 72 | **10** | 12 / 576 | 1.8 M |
| B4_eps2_Qs0_s0000 (isotropic cone) | 21 | 2880 | **10** | 7,446 / 20,106,720 | 0.83 M |
| B4_eps2_Qs2_s0001 | 30 | 48 | **10** | 713 / 16,872 | 4.8 M |
| B4_eps2_Qs0_s0011 | 21 | 144 | **10** | 15,509 / 2,226,744 | 11.5 M |

No class has a valid multiset at N = 11. The full counts per N are in `runs/d2m4_exh.txt`, and the job log is `runs/d2m4_exh.log`.

**Do the N = 10 survivors need 4 forms? (`rd_m4_mmin.sh`)**
* For every orbit representative, b = G(Hx) was taken with the class's unique G, and then r_min and m_min were computed (`runs/d2m4_valid10_ranks.txt`).
* All 26,932 representatives have **m_min ≤ 3**: 26,722 have m_min = 2 and 210 have m_min = 3. In terms of r_min, 26,764 have r_min = 2 and 168 have r_min = 3.
* All are confirmed valid by the independent F₂ solve.
* So the N = 10 survivors of every m = 4 class are already among the m ≤ 3 survivors.

**Updated low-rank table.**

| | result |
|---|---|
| N*(r) for r_min ≤ 3 | **10, exact** (both types: m = 3 shifted and m = 4 with an independent linear part) |
| r_min = 4 with the linear part in the row space | m = 4, so also 10 exactly |
| open for N ≥ 11 | only b with m_min ≥ 5 |

**Consequence for N = 11.** Validity is deletion-closed, and deleting a variable lowers m_min by at most 2.
* A valid b at N = 11 must have **m_min ≥ 5**.
* Its eleven 10-variable restrictions are valid with m_min ≥ 3. Each has m_min exactly 3 or m_min ≥ 5, because no valid N = 10 b has m_min = 4.
* If one could show that valid N = 10 b have m_min ≤ 4 (every one found so far does), then N = 11 reduces to b with m_min = 5 whose eleven restrictions all have m_min = 3.

## 2. The N = 9 → 10 cliff (`rd_cliff.c`)

**Parents.** These are the same 18 valid N = 9 pairs as in `rank_dichotomy_d2.md`, regenerated deterministically (`rd_highrank exhaust … 3` and `NOSORT=1 … 4`, with `DUMPB=9`) into `runs/d2_cliff_parents_N9.txt`.
* r_min: 5 for 2 parents, 6 for 14, and 7 for 2.
* All have |Z(b)\0| = 162.
* They form 9 pairs with identical slice statistics.

**Slice reduction (exact).** An extension is b' = b + x₁₀·ℓ(x), with ℓ an affine F₃ form (3¹⁰ choices). Every valid q' restricts at x₁₀ = 0 to a valid q for the parent. So q' = q + x₁₀·λ(x) with λ affine over F₂.
* With f = 1 + q, the extension is valid iff some admissible f agrees with an affine F₂ function on the slice W_ℓ = {x ∈ F₂⁹ : b(x) + ℓ(x) = 0}.
* If q is unique (κ = 1), the smallest slice certificate is a 2-flat in W_ℓ on which f sums to 1, i.e. B_f(u, d) = 1.
* The smallest **full** certificate is a weight-8 dual codeword through x₁₀. That is a 3-dim linear V = V₀ ∪ (a + V₀) with V₀ a 2-subspace of Z(b) ∪ 0 and a + V₀ ⊆ W_ℓ. (8 is the minimum weight of RM(7, 10) = RM(2, 10)^⊥.)

**Results (all 18 parents × 59,049 extensions = 1,062,882; `runs/d2_cliff_N9to10.txt`).**

| quantity | result |
|---|---|
| parent κ (quadrics through Z\0) | 1 for all 18: q is unique |
| valid extensions (full N = 10 F₂ solve) | **0** |
| slice test vs full solve | agree on all 1,062,882 |
| κ₁₀ = 56 − rank of the evaluation matrix | **0 for every extension** (Z(b')\0 spans RM(2, 10)*) |
| 2-flat slice certificate present | 1,062,882 / 1,062,882 |
| **weight-8 dual codeword through x₁₀** | **1,062,882 / 1,062,882** |
| number of such 3-subspaces per extension (4 parents, `COUNT8=1`) | min 378–689, mean ≈ 2,150 |
| parent 2-subspaces V₀ ⊆ Z ∪ 0 | 1,336–1,600 (and no 3-subspace) |
| \|W_ℓ\| | 110–229 |

* The weight-8 claim was rechecked by brute force in pure Python on 7 random extensions of two parents (`rd_cliff_check.py`).
* Weights 12 and 14 never matter here. The certificate is always the minimum-weight codeword.
* The count matches the random model. There are 1,336 × 2⁹ / 4 ≈ 171k translates a + V₀, each of which lies inside W_ℓ with probability about (1/3)⁴, giving about 2,100. The observed mean is 2,150, and even the worst ℓ leaves hundreds.

**Control: a low-rank parent that does extend.** The norm form w_A² + w_B² on 5 + 4 variables (r_min = 2) behaves very differently (`runs/d2_cliff_control.txt`):
* |Z\0| = 54, κ = 12, and only 40 2-subspaces.
* 91 of its 59,049 extensions avoid every weight-8 codeword, and 13 are valid (slice test and full solve agree).
* κ₁₀ ranges from 0 to 11.
* So the cliff is a density effect. The high-rank parents carry 160 zeros, κ = 1 and more than 1,300 2-subspaces, which leaves no room. The structured parent has a thin, additively closed zero set.

## 3. Does the cliff mechanism lift to d = 3?

**As a mechanism, yes.**
* A valid degree-d parent has no (d+1)-dim linear subspace in Z ∪ 0, but generically many d-dim ones.
* An extension by x_{N+1}·ρ (with ρ of degree ≤ d − 1 over F₃) dies as soon as a translate a + V₀ of one of them lies in the slice {b + ρ = 0}. That yields a (d+1)-subspace through the new variable: the weight-2^{d+1} certificate, i.e. the "no (d+1)-dim subspace" obstruction of `README.md`.
* At d = 3, N ≈ 28, the random-model count of such translates is enormous. So generic (high-rank) parents should die at the first extension exactly as here.

**As a proof, no.**
* One needs "every slice W_ρ contains a translate of some parent d-subspace". That is a density / Ramsey statement for d-flats in level sets of degree-(d−1) twists.
* The control shows structured parents with thin, additively closed zero sets escape it. These are exactly the low-rank b that the Olson half handles.
* Making the high-rank side rigorous needs a uniform lower bound on (d+1)-subspace counts in Z(b) ∪ 0 for b of high rank modulo the Boolean ideal. For d ~ log N this is the same density–subspace barrier noted in `README.md` §5.

**What changes at d = 2.** The low-rank half now covers every b with m_min ≤ 4, which is r_min ≤ 3, with N_max = 10. A valid N = 11 pair would need m_min ≥ 5.

## Files
* `rd_lowrank.c`: symmetry reduction plus `PREFIX`, `CHILDREN`, `DUMP`; `SYM=0` gives the old behaviour.
* `rd_f3sym.h`: stabilizers.
* `rd_m4classes.c`: class completeness, and `reps MASK` lists the G with a given zero set.
* `rd_m4_driver.py`: split exhaustive run.
* `rd_m4_mmin.sh`: ranks of the N = 10 survivors.
* `rd_gh2b.py`: accepts `G=digits`.
* `rd_highrank.c`: `DUMPB`.
* `rd_cliff.c` (`COUNT8`) and `rd_cliff_check.py`.
* Logs: `runs/d2m4_*`, `runs/d2_cliff_*`.
