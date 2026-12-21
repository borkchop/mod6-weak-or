# Wave 45: hunting λ > 2 (c > 1/2), in progress

## What the λ < 2 barrier actually rests on (audit of `docs/wave33b_lambda_barrier.md`)

For symmetric covering pairs, λ < 2 is not a theorem. It follows from two
facts, only the first of which is partly proved:

1. **The pure ternary run, W3(d3) ≤ 2·d3.** This is proved at d3 = 3^b and was enumerated through d3 = 36. For d2 = 0 it holds for every F, symmetric or not, by the degree of δ₀: 1 − F² = δ₀ forces N ≤ 2·d3.
2. **The product inequality, W + 1 ≤ (W3(d3) + 1)(d2 + 1).** This was only checked: exhaustively for d2 ≤ 63 with d3 ≤ 13, plus SMT spot checks at d3 = 27 (which skipped d2 = 2).

The proven cap only gives λ ≤ 3. The lifts (Lean: `lift2_covers`, `lift3_covers`) preserve λ, so a single finite pair with W + 1 > 2(d2 + 1)(d3 + 1) would give c = λ/4 > 1/2.

## Lane 1: exact symmetric sweep beyond the checked box

`lambda_sweep.py` computes W(d2, d3) exactly, using an incremental CaDiCaL instance with prefix selectors. It reproduces 10 known values:

- W(0, 9) = 18 and W(0, 27) = 54;
- the diagonal values 5, 8, 27, 36, 53, 62 and 151;
- W(1, 27) = 109.

`rho.py` reports ρ = (W + 1)/((W3 + 1)(d2 + 1)). Any ρ > 1 would falsify fact 2.

Box d2 = 0..31, d3 = 14..60, complete (1,504 cells, every W exact): see `sweep_d2_0_31_d3_14_60.tsv`.

- **No λ > 2.** The maximum λ is 55/28 = 1.964286, reached only by the lifted degree-27 seed at d2 = 2^i − 1.
- **The product inequality holds throughout.** The maximum ρ is exactly 1, with zero violations.
- **Every distinct λ > 1.9 passes the independent checker.** The values are 55/28, 1679/868, 56/29, 59/31 and 799/420 (`witnesses/`), and each gives `VERIFIED` and `TAMPER_REJECTED` from `scripts/verify_lambda_pair.py`.

For pure ternary runs, W3(d3) = d3 + 3^b when 3^b ≤ d3 < 2·3^b, and W3(d3) = 2·3^b up to the next power of 3. This never exceeds 2·d3.

## Lane 2: unbalanced multi-block covering

- **The DGY block variant holds.** The family is a product of Johnson schemes with block weights (n_i), and its size matches C(h, N) to leading order. So c = λ_eff/4 for any infinite block family with D2 ≈ D3.
- **Seeds give no gain.** Two-block maxima at the seeds (1, 9), (2, 9) and (3, 9) equal 1D: 37, 48 and 75. At (1, 9), every split at N = 38..40 is UNSAT.
- **Lift test, first witness: the d = 6 two-block gain (66 vs 62, so N + 1 = 67).**
  - The ternary lift to (d2, d3) = (6, 20) carries the gain: (14, 188) is SAT, N + 1 = 203 = 3·67 + 2, and 1D gives 188.
  - The binary lift to (13, 6) does **not** carry it. The exact two-block maximum over all splits is 129 = 125 + 4, where 1D gives 125. The gain stays additive, and λ₂ falls from 1.367 to 1.327.
- **Lift test, second witness: the d = 7 two-block gain (77 vs 71, from shape (6, 71)).**
  - The ternary lift carries it: at (7, 23), the box (20, 215) is SAT, where 1D gives 215.
  - The binary lift does not: at (15, 7), the exact two-block maximum over all splits is 149 = 143 + 6, where 1D gives 143. The gain stays +6 instead of doubling.
- **Consequence.** Rebalancing a λ-optimal seed (small d2) needs unboundedly many binary doublings, and those reduce any block gain to O(1). λ_eff then tends to the 1D λ. A finite block gain at such a seed (for example +3 at (1, 9), seed λ₂ = 2.05) would be a finite bump, not c > 1/2.

## Checker

`scripts/verify_lambda_pair.py` evaluates `math.comb` directly on [1, W], computes λ as an exact fraction, and runs single-coefficient tamper tests. It accepts the degree-9 seed control (λ = 19/10) and rejects a false W = 19 claim. No λ > 2 candidate has existed to check.

## Lane 3: design-restricted (non-symmetric family) Grolmusz step, up-front check

Setup: 𝓕 is a family of w-subsets of [h] whose pairwise intersections lie in
L. The polynomial is P(z) = g(w − |z|), with g = CRT(g2, g3) of binomial
degrees (d2, d3). The pair only needs to be nonzero on S = w − L, together
with g(0) = 0.

**Exact exponent.** Suppose |𝓕| = h^{k(1+o(1))} with h = D^a and w = Θ(D²).
Then log|𝓕| ≈ k(a − 2) ln D, and DGY gives

    c = κ (a − 2)/(a − 1)^2,  maximized at a = 3:  c = κ/4,  with κ = k / ((d2+1)(d3+1)).

The density loss relative to C(h, w) is already inside k: k = w for all
w-sets, and k ≤ |L| < w for a restricted family (Ray-Chaudhuri–Wilson).

- **Threshold for c > 1/2:** κ > 2.
- **Progress against the symmetric construction at equal degree:** ρ_design = k/(W_sym(d2, d3) + 1). Since κ_sym = λ_sym ≤ 55/28 in the checked box, c > 1/2 needs ρ_design > 2/λ_sym ≈ 1.02.

**Arithmetic-progression L gives no gain (proof).** Deza–Erdős–Frankl says that
exponent |L| needs a divisibility chain. If L is an arithmetic progression
with difference e, then e | (w − l_max), so S = e·[m₀, m₀ + s − 1] is a dilated
run. Composition with s ↦ es preserves binomial degree (`hasBinDeg_comp_mul`),
and so does translation. The run lies between two common zeros of the pair,
so s ≤ W_sym. Hence k ≤ |L| ≤ W_sym. Packings ("all intersections < s")
are the case e = 1.

**The remaining loophole: multi-scale chains.** Take gaps g₁ | g₂ | … with
small gaps at low intersections. Each segment of S lies in g_i·ℤ, and the
Deza–Erdős–Frankl bound would allow k = Σ(segment lengths). Example at degree
(1, 1), where the common zeros are 6ℤ: S = {5, 10, 15, 20, 25, 26, 27, 28, 29}
avoids 6ℤ and gives |L| = 9, against W_sym = 5.

Explicit constructions reach only the single-scale exponent. A forbidden
mixed intersection (for example 5a + b with b < 4) forces the scales to use
disjoint pools, so |𝓕| ~ h^{5 − 4α} ≤ h^5. Whether any chain family attains
h^{|L|} with h = poly(w) is the classical Deza–Erdős–Frankl / Füredi (1983)
exponent question.

`chain_exponent.py` decides max |𝓕| exactly for small h, but this cannot
settle the question. For L = {0, 1, 3} with w = 5, the counts are 1, 3, 7, 14
and 16 at h = 6..10. At h = 9 that already exceeds the Deza–Erdős–Frankl
value of 10.8, because the bound holds only for h > h₀(w). The decisive step
is theory or a structured construction, not brute force.

### Literature check on chain exponents (Füredi 1983; Frankl–Füredi; 2025 survey)

- **Upper bound (rigorous, Füredi's structure theorem).** A positive fraction F* of any (n, k, L)-family has an intersection-closed structure ℳ ⊆ 2^[k] with all sizes in L. Each A ∈ F* owns an r(ℳ)-subset that no other member contains, where r(ℳ) is the size of the smallest set not covered by ℳ. So the exponent is at most max r(ℳ).
- **Deza–Erdős–Frankl.** The divisibility chain is necessary for Θ(n^{|L|}), but not sufficient.
  - |L| = 2: the exponent is 1 or 2 (Babai–Frankl).
  - |L| = 3: necessary and sufficient conditions for Θ(n³) are unknown.
  - Non-integer exponents occur: Θ(n^{3/2}) (Frankl) and Θ(n^{4/3}) (Füredi).
  - Source: the delta-system survey, arXiv:2508.20132, §0.2.5 and §0.4.
- **The 2025 result** "Θ(n^{|L|}) iff ℓ₁, …, ℓ_s, k form an arithmetic progression" (Zhao–Zhang, arXiv:2503.16229) concerns a graph variant: cliques with L-intersecting r-cliques. It does not settle plain families.
- **No construction** in the literature attains exponent |L| for multi-point, multi-scale chains. The geometric (affine-flat) chains {0, 1, q, …, q^{d−1}} do attain it, but they have |L| ≈ log w, so κ → 0.

### New closure: chains with a pure-prime covering

If the covering is pure mod p (one of g2, g3 identically zero), then P(z) = g_p(w − |z|) gives an MV family over the prime ℤ/p. The prime bound |F| ≤ C(n + p − 2, p − 1), with n = C(h, ≤ d), caps the exponent at (p − 1)·d_p. That is the symmetric value (W3 ≤ 2·d3, and W2 ≤ d2).

Example: the smallest gaining chain is L = {0, 1, 3} with w = 5. Its covered set S = {2, 4, 5} avoids 3ℤ at degree (0, 1), and the Deza–Erdős–Frankl value is h³. The cap gives at most h² ≍ (h + 1)², matching the explicit construction. The Deza–Erdős–Frankl bound is therefore not attained there.

### Status of lane 3

- **Closed:** arithmetic-progression chains (proof above), pure-prime chains (prime MV bound), and geometric chains (κ → 0).
- **Open:** only mixed mod-2/mod-3 multi-scale chains, where no polynomial bound exists. Deciding them amounts to building composite-modulus restricted-intersection set systems beyond Grolmusz, which is the open problem itself.
- **No construction** with κ > 2 exists, in the literature or in this repository.
