# Wave 47 — the `s = 1` boundary of `N + 1 ≤ (d_q + 1)(2s + 1)`

**Verdict.** The inequality **holds** at `s = 1` for every `N`. The proof is a three-line
product-dual argument, and the boundary is **tight**: equality holds at every `N ≡ 2 (mod 3)`.
The computations below (exact through `N = 20`, certified through `N = 60`) found no
violation and no disagreement with the closed form.

## Setting

`s = s₃(Z(q)) = 1` means some linear `F = Σ cᵢxᵢ` over F₃ has `F ∈ {±1}` on `Z(q) \ {0}`.
Equivalently, `q = 1` on `Z(F) \ {0}`. Up to coordinate order, `F` is fixed by the class sizes
`(n0, n1, n2)` of `cᵢ = 0, 1, 2`. The least `d_q` for that `F` is the binary origin degree
`o₂(Z(F))`: the least degree of a binary `g` with `g(0) = 1` and `g = 0` on `Z(F) \ {0}`,
with `q = 1 + g`. At `s = 1` the inequality reads `o₂(Z(F)) ≥ ⌈(N − 2)/3⌉`, and
`⌈(N − 2)/3⌉ = ⌊N/3⌋` for every `N`.

## Theorem (`s = 1`)

    o₂(Z(F)) = n0 + min(n1, n2) + ⌊|n1 − n2| / 3⌋ ≥ ⌊N/3⌋,

The minimum over `F` is exactly `⌊N/3⌋`, attained by `F = Σ xᵢ`. So the largest `N` with
`d_q ≤ d` at `s = 1` is `3d + 2`. Equivalently `N + 1 ≤ 3(d_q + 1)`, with equality at every `d`.
This matches the calibration values `d = 1 → 5` and `d = 2 → 8`.

**Lower bound (proved for all N).**

1. *Collapse lemma (any s).* Let `B₁, …, B_t` be disjoint nonempty blocks, with the other
   coordinates set to 0. Let `φ(z) = Σ zᵢ 1_{Bᵢ}`. If `y'` is a dual for `Z(F∘φ)` at degree
   `k`, then its push-forward `y(φ(z)) = y'(z)` is a dual for `Z(F)` at degree `k`. The reason
   is that a monomial `m` touches at most `|m|` blocks, and its superset sum is the superset sum
   of `y'` over the touched blocks (or 0 if `m` leaves the blocks). So
   `o₂(Z(F)) ≥ o₂(Z(F∘φ))`.
2. *Zero cube.* If `F∘φ ≡ 0` on `{0,1}^t`, the push-forward of the all-ones dual on the
   `t`-cube gives `o₂ ≥ t`. Concretely, `y = 1` on all unions of blocks. The superset sum of a
   monomial is `2^{#blocks it misses}`, which is even unless it touches every block.
3. *s = 1.* `F∘φ ≡ 0` iff every block is zero-sum mod 3. Take singletons with `c = 0`,
   opposite pairs `(1, 2)`, and same-sign triples. This gives
   `t = n0 + min + ⌊|n1−n2|/3⌋ ≥ ⌊N/3⌋`. Equivalently, any 3 coordinates contain a zero-sum
   block (Boolean Chevalley–Warning: `3 > 2·deg F`).

**Upper bound.** For `F = Σ xᵢ` (proved for all N), take a symmetric `g = Σ_{j≤d} a_j e_j`
with `d = ⌊N/3⌋`. It needs `Σ_j a_j C(3t, j) ≡ δ_{t0}` for `t = 0..d`. Over ℤ,
`C(3t, j) = Σ_{i≤j} C(t, i)·[yʲ]((1+y)³ − 1)ⁱ`. This matrix is lower triangular with diagonal
`3ʲ`, which is odd. The matrix `[C(t, i)]` is unitriangular. So the system is invertible mod 2.
For general `(n0, n1, n2)` the upper bound is verified, not proved: a three-block-invariant `g`
of exactly that degree exists for every partition with `N ≤ 60`.

## Computations

| step | what | result |
|---|---|---|
| 1 | `o2lin.c`: exact unrestricted F₂ elimination (all monomials, cutting planes, explicit dual extraction), all `(n0, n1 ≥ n2)` for N ≤ 20 and all `(n0, n1, n2)` for N ≤ 12 | 526 runs. 498 are exact, and every one equals the closed form. The other 28 are interior partitions whose exact value needs more than 25k columns; for those the engine certifies `o₂ ≥ ⌈(N−2)/3⌉` unrestricted. 0 mismatches. |
| 1 | calibration | max N with `min o₂ ≤ 1` is 5, and with `≤ 2` is 8 |
| 1 | all 1,770 partitions, N = 1..20 | exact: product-dual lower bound = invariant-g upper bound on every one ([table](data/exact_N1_20.tsv)) |
| 2 | `invsolve.c`: three-block-invariant duals and g, N = 1..60, `n1 ≥ n2` (the mirror is the same set) | invariant g matches the closed form on all 20,335 partitions |
| 2 | three-block-invariant **duals** at `k = ⌈(N−2)/3⌉ − 1`, N = 21..60 | **only 15,573 / 19,390 (80%) exist, and only 3 of the 95 binding partitions** (o₂ = ⌊N/3⌋) have one |
| 2 | product duals (pairs / triples / singletons), every `(n0, n1, n2)`, N = 1..60 | 39,710 certificates, all reach the required degree |
| 3 | `scripts/verify_s1_boundary.py` (no shared code) | see below |

Per-N minima: [min_by_N.tsv](data/min_by_N.tsv). Every row has `min o₂ = ⌊N/3⌋` and slack
`3(d+1) − (N+1) ∈ {2, 1, 0}` for `N ≡ 0, 1, 2 (mod 3)`.

**Why plain three-block-invariant duals fail.** Over F₂, averaging over `S_{n1}` is not
invertible. Already at `(n1, n2) = (6, 0)` no S₆-invariant dual exists at k = 1, yet the true
`o₂` is 2. The engine's dual there is not symmetric. At `(4, 2)` the engine returned exactly
the product of two pair duals, `{0, x₂x₅, x₁x₆, x₁x₂x₅x₆}`, which led to the lemma above. The
product dual is invariant only under the wreath product of the pair and triple blocks.

### Verification (step 3)

Each certificate kind gets the rigid tampers that apply to it. Duals are tampered by dropping
the origin, adding a non-Z point, and raising the claimed degree by one. Each `g` is tampered by
`g + 1`, by adding `x^m` for a minimal zero `m`, and by lowering the claimed degree by one.

* Engine certificates (explicit duals and g, full cube): 1,020 checked, `VERIFIED`, `TAMPER_REJECTED`
  ([log](data/verify_engine.log), certificates in [engine_certificates.tar.xz](data/engine_certificates.tar.xz)).
  Hand-corrupted copies (one support point or one monomial deleted) give `NOT_VERIFIED`.
* Product duals, N = 1..60: 39,710 checked. Each factor is checked on its own coordinates and
  each certificate at N ≤ 22 is expanded to the full cube. Result: `VERIFIED`,
  `TAMPER_REJECTED` ([log](data/verify_product.log)).
* Three-block-invariant duals and g, N = 1..60: 36,725 checked (20,335 g, 16,390 duals), using
  exact `math.comb` parity tables per block and full-cube expansion at N ≤ 22. Result:
  `VERIFIED`, `TAMPER_REJECTED` ([log](data/verify_invariant.log)). A hand-corrupted pair at
  (0, 30, 10) gives `NOT_VERIFIED`.

## Does the pattern reach the interior (`s ≥ 2`)?

* **The collapse lemma holds for every `s`.** Combined with Boolean Chevalley–Warning on the
  F₃ side, it proves the **`d = 1` row for every `s`**. Write `g = 1 + Σ_{i∈A} xᵢ`. Pair up `A`
  and keep the other coordinates as singletons, giving `t ≥ ⌊N/2⌋` blocks. On that collapsed
  cube `g ≡ 1`. If `t ≥ 2s + 1`, `F∘φ` has a nonzero zero, which contradicts `g = 0` on
  `Z(F) \ {0}`. So `d_q = 1` forces `N ≤ 4s + 1`, which is `N + 1 ≤ 2(2s + 1)`. It is tight
  where symmetric data exists: Wave 45's `W(1, 27) = 109 = 4·27 + 1`.
* **Product (zero-cube) duals cannot prove the general interior.** For `s = 2` a zero cube of
  dimension `t` needs `t` linear and `C(t, 2)` cross coefficients of `F∘φ` to vanish. For a
  uniformly random quadratic `F` these are independent and uniform. So the expected number of
  zero cubes is at most `(t + 1)^N · 3^{−t − C(t,2)}`, which tends to 0 at `t ≈ N/5` once
  `N ≳ 200`. A greedy Chevalley–Warning choice of blocks only reaches `t ~ √N`. A proof of
  the interior therefore needs duals that are not products: the cross-derivative constraints
  must be paid for jointly, not block by block.
* **The `d ≥ 2` rows fail on the F₂ side as well.** The mirrored route asks for `m = 2s + 1`
  blocks of at most `d + 1` coordinates on which `g ≡ 1`. That already fails for `g = 1 + e₂`:
  `C(w, 2)` is even on all subset sums only if the blocks have size ≡ 0 (mod 4), with at most
  one singleton. So it needs about 4 coordinates per block, not 3.

What the boundary proof does give in general is a **mixed Chevalley–Warning** form of the
inequality. For binary `g` of degree `d` with `g(0) = 1`, and ternary `F` of degree `s` with
`F(0) = 0`, on `N ≥ (d + 1)(2s + 1)` Boolean variables, there should be an `x ≠ 0` with
`F(x) = 0` and `g(x) = 1`. This is proved for `s = 1` (all `d`), for `d = 0` (all `s`) and for
`d = 1` (all `s`).

## Reproduce

```sh
gcc -O3 -march=native -o o2lin experiments/wave47_s1_boundary/o2lin.c
gcc -O3 -march=native -o invsolve experiments/wave47_s1_boundary/invsolve.c
./o2lin 20 0 20 0 6 /tmp/c_20_0_20_0         # exact o2 = 6, writes .g and .y (~5 min)
mkdir -p /tmp/inv && ./invsolve 1 60 /tmp/inv > invariant_1_60.tsv   # ~45 min
python3 experiments/wave47_s1_boundary/summarize.py data/engine_results.tsv invariant_1_60.tsv data
python3 scripts/verify_s1_boundary.py explicit DIR_OF_o2lin_OUTPUTS
python3 scripts/verify_s1_boundary.py invariant /tmp/inv invariant_1_60.tsv
python3 scripts/verify_s1_boundary.py product 1 60
```
