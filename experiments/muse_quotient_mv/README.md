# Quotient-ring weight-slice CRT matching vectors over Z/6

## Headline

1. **bad = 0 everywhere.** We tested 117 (n, w, pair) configurations, with n = 12..24 and w near n/2. Every Z/6 family has bad = 0. 48 of them (M ≤ 13,000) were checked by brute force on all M² inner products, from raw Z/6 vectors, with `verify_mv6.py`. On J(24,12) the searched pair (d2, d3) = (1, 3) gives a certified dimension m = 2024 for M = 2,704,156 vectors. The BBR pair on the same slice needs degree 7, i.e. m ≤ 346,104.
2. **Constant.** Symmetric pairs (g2 over F_2, g3 over F_3) on the Johnson slice give
   `M = exp((λ/4 − o(1)) (ln m)² / ln ln m)`, where `λ = (W+1)/((d2+1)(d3+1))` and W is the covered distance range.
   Some λ values:

   | pair | λ | c = λ/4 | status |
   |---|---|---|---|
   | BBR ([s≢0 mod 2^a], [s≢0 mod 3^b]) | 1 | 0.25 | Kutin-type baseline |
   | Bhowmick–Lovett mod-3 exact-zero-set poly | 1.5 | 0.375 | **prior art** (arXiv 1412.4719, App. A) |
   | mixed degree-3 seed, W = 27 | 1.75 | 0.4375 | exhaustive search |
   | pure F_3 seed, degree 9, W = 18 | **1.9** | **0.475** | **Lean-checked** (combinatorial core) |
   | pure F_3 seed, degree 3^{b−1}, W = 2·3^{b−1} | → 2 | → 0.5 | verified numerically for b ≤ 5 |

   The doubling and tripling lifts preserve λ. A seed (d2, d3, W) therefore yields an infinite family with degrees (2^i(d2+1) − 1, 3^j(d3+1) − 1) and range 2^i 3^j (W+1) − 1.

## What is proved, what is computed, what is open

**Lean 4** (`Mod6WeakOR/QuotientMVLift.lean`). `lake build` passes with no `sorry` and no `native_decide`. The axioms are only `propext`, `Classical.choice`, `Quot.sound` (see `Mod6WeakOR/Axioms.lean`). Proved:

- `hasBinDeg_iff_fwdDiff`, `hasBinDeg_comp_mul`, `hasBinDeg_periodic`: binomial-basis degree via forward differences, under s ↦ αs, and p^k-periodicity.
- `lift2_hasBinDeg`, `lift2_covers`, `lift3_hasBinDeg`, `lift3_covers`: the doubling and tripling lifting maps, with degree 2d+1 / 3d+2 and covered range 2W+1 / 3W+2.
- `seed3_values`, `seed_covers`: the degree-9 F_3 seed covers [1, 18].
- `liftFamily i j`: for all i, j there are g2 of degree 2^i − 1 and g3 of degree 10·3^j − 1 covering [1, 19·2^i·3^j − 1].
- `instance_W303`: the a = 4, j = 2 instance (degrees 15 and 9) covers W = 303.
- `mv_of_covers`, `mv_dimension`, `mv_liftFamily`: any covering pair gives an explicit Z/6 matching-vector family on J(n, w), w ≤ W, of dimension Σ_{k≤D} C(n,k). Here ⟨u_x, v_y⟩ = 0 iff x = y, with the CRT encoding 3·U2 + 4·U3.

**Not in Lean (paper-level):**
- the binomial asymptotics turning λ into c = λ/4 (`s3_asymptotic.py` gives the derivation and finite-L numbers);
- the general pure seed of degree 3^{b−1} (λ → 2). Only b = 3 is formalised; b = 2..5 are checked by `verify_seeds_lifts.py`.

**Searched and not found: λ > 2.**
- `lambda_search.c` uses exact F_2 linear algebra over every F_3 class. With d2 ≤ 63 and d3 ≤ 13 the maximum is exactly 1.9 (`lambda_table.tsv`), reached only by the pure degree-9 seed and its lifts.
- `sym_weakor_search.c` gives exhaustive W(d2, d3) (`sym_weakor_table.tsv`). For d2 = d3 = D = 1..13: W = 5, 8, 27, 36, 53, 62, 71, 80, 151, 184, 227, 270, 313.
- For any symmetric slice pair, W + 1 ≤ min((2d3+1)·2^⌈log2(d2+1)⌉, (d2+1)·3^⌈log3(d3+1)⌉), so the method is capped at λ ≤ 3, i.e. c ≤ 3/4.

**Normalisation caveats.**
- Kutin (2002, CPC 11(5), doi:10.1017/S0963548302005242) is closed access, so we could not check his exact constant or the role of W = 2d. His abstract (Frankl-type set systems + BBR polynomials) matches our λ = 1 baseline, c = 1/4.
- Grolmusz (2000) states only that c is "roughly p_r^{−r}", about 1/9 for Z/6, with an n-ary alphabet. In our accounting that alphabet gives c = 2λ/9.
- **Before claiming a record, the c > 1/4 statement must be checked against Kutin's actual Theorem 1 and against later work (Bhowmick–Lovett, Dvir–Gopi, Beimel et al. eprint 2023/1158).** BL already exceed λ = 1.
- Finite-size c_eff converges slowly. At ln m = 10^12 the degree-9 family is about 1.6× BBR, not yet at the limit ratio 1.9.

## Steps and files

| step | script | output |
|---|---|---|
| 1 monomial collapse on J(n,w) | `s1_slice_monomial_rank.py` | `s1_slice_monomial_rank.tsv` |
| 2 exact CRT factorisations | `s2_crt_slice.py` | `s2_crt_slice.tsv`, `families/*.npz` (git-ignored, regenerable) |
| 3 asymptotic constant | `s3_asymptotic.py` | `s3_asymptotic.tsv` |
| 4 verifiers | `verify_mv6.py`, `verify_seeds_lifts.py` | prints `VERIFIED` / `TAMPER_REJECTED` |
| seed search | `sym_weakor_search.c`, `lambda_search.c` | `sym_weakor_table.tsv`, `lambda_table.tsv` |

The shared code is `mvlib.py` (slices, Gram blocks, certified rank samples) and `pairs.py` (BBR / exact3 / search pairs, lift2 / lift3). `fp_linalg.c` is an F_2 / F_3 Gaussian-elimination helper. The C programs are compiled on demand into `build/` with `gcc -O3 -march=native -fopenmp`.

**Step 1.**
- For all n = 12..24, w ∈ {n/2−2, …, n/2}, d ∈ {2,3,4} and p ∈ {2,3}, rank_{F_p} of the degree-d monomial matrix on J(n,w) is exactly C(n,d). It is certified by a column sample reaching the Q-rank upper bound.
- The slice collapses Σ_{j≤d} C(n,j) to C(n,d). That is a 1 + O(d/n) saving, irrelevant asymptotically.

**Step 2.**
- Every row has bad = 0.
- The Gram F_p-ranks are sometimes strictly below C(n,d), e.g. 166 < 220 at n=12, w=6, d2=3. These are lower-order effects.
- Not done: binary/ternary linear-code slices (the second half of step 2) were not tested.

**Verifiers.**
- `verify_mv6.py`: all 48 saved families PASS on all M² products. Its 7 tamper modes (duplicate u, zero v, off-by-one entry, swapped v, random u, out-of-range entry, dropped coordinate) are all rejected; the tamper runs covered n = 12, 16, 17.
- `verify_seeds_lifts.py`: independent of `pairs.py` and `mvlib.py`. It re-checks the seeds b = 2..5, their lifts and the W = 303 instance, and rejects 7 tampers. One of these is the naive pairing g3(s) with [s ≢ 0 mod 16]: the raw seed vanishes on the block {0} ∪ [19, 26] mod 27, so that pairing only reaches W = 47. The correct lift uses g3(α s) with α = 16⁻¹ mod 27 = 22, which spreads the zero set to {0,1,6,7,11,12,17,22,23} mod 27. The first common zero is then 304 = 16·19.

## Reproduce

```bash
for n in $(seq 12 24); do python3 s1_slice_monomial_rank.py $n; python3 s2_crt_slice.py $n; done
python3 s3_asymptotic.py
```

```bash
python3 verify_seeds_lifts.py && python3 verify_mv6.py families/*.npz
```

```bash
cd ../.. && lake build Mod6WeakOR.QuotientMVLift
```

Each script stays under the 3-minute budget.
