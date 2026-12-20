# Coupled (q, b) probe at d = 2: subspace-free b and minimal odd circuits

Setting: q ∈ F₂[x], b ∈ F₃[x] multilinear, deg ≤ 2, zero constant term; valid iff Z(q) ∩ Z(b) = {0}.
For fixed b, q exists iff the F₂ system "q(x) = 1 for x ∈ Z(b)\{0}" is consistent (exact solve over the
C(N,≤2) monomials).  If it is inconsistent, a certificate is an odd set S ⊆ Z(b)\{0} with
Σ_{x∈S} x^m = 0 for every monomial 1 ≤ deg m ≤ 2; equivalently C = S ∪ {0} is a codeword of
RM(N−3, N) = RM(2, N)^⊥ through 0 lying in Z(b) ∪ {0}.  Weight 8 ⇔ C is a 3-dim linear subspace
("subspace-free" b exclude exactly these).  RM(N−3,N) has no weights strictly between 8 and 16 other
than 12 and 14, so for subspace-free b the minimum certificate weight is ≥ 12.

## Tools
- `coupled.c` — `coupled N d seeds iters [seedoff] [T0]`: random b (iters = 0) or annealing on the number of
  (d+1)-dim subspaces in Z(b) ∪ {0}; for subspace-free b, exact F₂ solve; on consistency, brute-force
  verification on all 2^N − 1 points (WIN); otherwise odd circuit + deletion filter.  `BM="rows"` evaluates a
  given b = xᵀMx.  `QUIET=1` prints only subspace-free b.
- `mincert2.py` — **certified** minimum certificate: CP-SAT feasibility at |C| = 12, 14, 16, … in turn; the
  first feasible weight is the minimum (all smaller weights proved infeasible).
- `classify_cert.py` — writes C as a Δ of ≤ 3 three-flats (flats spanned by 4 points of C).
- `outlier20.py`, `outlier20_decomp.py` — the weight-20 case below.
- `bcube.c`, `bcsat.py` — block-cube relaxation (see last section).

## Results (all certificates RM-dual-checked; minima certified by infeasibility of every smaller weight)

| N | sampler | b tried | subspace-free | q exists (verified) | inconsistent |
|---|---|---|---|---|---|
| 6 | uniform random | 300 | 183 | 149 | 34 |
| 7 | uniform random | 300 | 54 | 4 | 50 |
| 8 | uniform random | 300 | 0 | – | – |
| 8 | annealing (T0 = 1) | 60 | 60 | **0** | 60 |
| 9 | annealing | 20 + 3 (2nd run stopped) | 1 + 1 | 0 | 2 (deletion-filter circuits, not certified; logged one has \|C\| = 18) |
| 10 | SAT (block-cube-free) | 1 | 1 | 1 (0 violations / 1023) | 0 |

Certified minimum |C| for every inconsistent subspace-free b:

| min \|C\| | structure | N = 6 | N = 7 | N = 8 |
|---|---|---|---|---|
| 12 | F₁ Δ F₂, two 3-flats meeting in a line (2 pts) | 24 | 37 | **60** |
| 14 | F₁ Δ F₂, two 3-flats meeting in a point | 5 | 7 | 0 |
| 16 | Δ of 3 three-flats, pairwise meets (0,2,2) | 1 | 2 | 0 |
| 16 | Δ of 3, meets (1,1,2) | 2 | 3 | 0 |
| 16 | Δ of 3, meets (2,2,2) | 2 | 0 | 0 |
| 20 | Δ of 4 three-flats (not of 3) | 0 | 1 | 0 |
| total | | 34 | 50 | 60 |

Structure: in the weight-12 case 0 ∈ F₁ \ F₂, so F₁ = V is a 3-dim linear subspace with exactly two
points {p, p+v} (the line V ∩ F₂) outside Z(b), and F₂ = p + span(v, w₁, w₂) contributes six more zeros.
Linear dim of span(C): 5 for weight 12, 6 for weight 14, 5–7 for weight 16.  So the dominant obstruction is a
"broken 3-subspace": a punctured 3-dim subspace with one line removed, completed by a second 3-flat
through that line.

### The weight-20 outlier (N = 7, `runs/outlier20_N7.txt`)
b = 2x₂+x₃+x₄+x₆+2x₇+2x₁x₃+x₂x₃+2x₁x₄+2x₂x₄+2x₁x₅+2x₂x₅+x₁x₆+x₂x₆+2x₃x₆+2x₄x₆+x₅x₆+x₂x₇+x₃x₇+2x₄x₇+2x₅x₇+x₆x₇,
|Z(b)\{0}| = 33.  Minimum certificate |C| = 20 (12, 14, 16, 18 infeasible).
- 1_C has ANF degree exactly 4: it is a codeword of RM(4,7) = RM(2,7)^⊥ but **not** of RM(3,7)
  (not orthogonal to cubics).  C spans F₂⁷ (affine dim 7).  Weights of S: 1,2,3⁵,4⁶,5⁶.
- Not a 4-flat Δ 3-flat.
- **Not a Δ of three 3-flats** — proof: if C = F₁ΔF₂ΔF₃ with |C| = 20, then 24 − 2P + 4T = 20
  (P = Σ pairwise intersections, T = triple intersection), and |Fᵢ ∩ C| = 8 − (|Fᵢ∩Fⱼ| + |Fᵢ∩Fₖ|) + 2T ≥ 6 + T,
  so every Fᵢ is spanned by 4 points of C; exhaustive search over those 3,256 flats finds none.
- **Is a Δ of four 3-flats**: |Fᵢ ∩ C| = 5, 6, 4, 5, pairwise meets 0, 2, 1, 1, 1, 1.
  No 3-flat meets C in more than 6 points.

## Reading
- Subspace-freeness is far from sufficient.  At N = 8 every one of 60 annealed subspace-free quadratics was
  inconsistent, and each was killed by a weight-12 "two 3-flats sharing a line" codeword.  At N = 6, 7 the
  smallest certificates are almost always 2-flat Δ's (weight 12/14); 3- and 4-flat Δ's occur only when Z(b) is
  sparse in a way that avoids those.
- The q-admissible b found so far at N ≥ 8 are all structured (symmetric, or norm forms with Z = ker H ∩ {0,1}^N);
  e.g. the SAT-found N = 10 b = 2(|x|² + (x₉+x₁₀)²) is the norm form with Z = {x₉=x₁₀=0, |x| ∈ {3,6}}
  and q = e₂(x₁..x₈), verified 0/1023.  Random/annealed non-symmetric b never admitted q beyond N = 7.
- So the effective obstruction family at d = 2 is {3-subspace, weight-12, weight-14} codewords through 0;
  any construction for N ≥ 11 has to dodge the weight-12 pattern, which is much denser than 3-subspaces.

## Block-cube relaxation, N ≥ 11 (stopped)
A 3-dim block cube in Z(b) ∪ {0} ⇔ disjoint nonempty A, B, C with zero F₃ Gram matrix [1_Xᵀ M 1_Y]
(b = xᵀMx).  If no symmetric M ∈ F₃^{11×11} avoided all such triples, N_max(d=2) = 10 would follow.
- `bcube` annealing: N = 10 reaches 0 in 7/8 seeds (sanity); N = 11 best **3** (12 seeds, 40k iters);
  N = 12 best 396 (1 seed).
- `bcsat.py` CEGAR (CaDiCaL): N = 10 SAT in 6 rounds; N = 11 still SAT at round 131 (2.7M clauses, models
  with 168–540 zero-Gram triples) when stopped.  **Undecided**; the N = 11 annealing result 3 suggests the
  block-cube statement alone may not close d = 2.
- d = 3, N = 28 was not attempted: counting 4-dim subspaces in a Z(b) of ~9·10⁷ points is infeasible here.
