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

Box d2 = 0..31, d3 = 14..60 (still running): see `sweep_d2_0_31_d3_14_60.tsv`. So far the maximum ρ is exactly 1, with zero violations. The maximum λ is 55/28 = 1.964286, reached by the lifted degree-27 seed.

For pure ternary runs, W3(d3) = d3 + 3^b when 3^b ≤ d3 < 2·3^b, and W3(d3) = 2·3^b up to the next power of 3. This never exceeds 2·d3.

## Lane 2: unbalanced multi-block covering

- **The DGY block variant holds.** The family is a product of Johnson schemes with block weights (n_i), and its size matches C(h, N) to leading order. So c = λ_eff/4 for any infinite block family with D2 ≈ D3.
- **Seeds give no gain.** Two-block maxima at the seeds (1, 9), (2, 9) and (3, 9) equal 1D: 37, 48 and 75. At (1, 9), every split at N = 38..40 is UNSAT.
- **Lift test on the d = 6 two-block gain (66 vs 62, so N + 1 = 67).**
  - The ternary lift to (d2, d3) = (6, 20) carries the gain: (14, 188) is SAT, N + 1 = 203 = 3·67 + 2, and 1D gives 188.
  - The binary lift to (13, 6) does **not** carry it. The exact two-block maximum over all splits is 129 = 125 + 4, where 1D gives 125. The gain stays additive, and λ₂ falls from 1.367 to 1.327.
- **Consequence.** Rebalancing a λ-optimal seed (small d2) needs unboundedly many binary doublings, and those reduce any block gain to O(1). λ_eff then tends to the 1D λ. A finite block gain at such a seed (for example +3 at (1, 9), seed λ₂ = 2.05) would be a finite bump, not c > 1/2.

## Checker

`scripts/verify_lambda_pair.py` evaluates `math.comb` directly on [1, W], computes λ as an exact fraction, and runs single-coefficient tamper tests. It accepts the degree-9 seed control (λ = 19/10) and rejects a false W = 19 claim. No λ > 2 candidate has existed to check.
