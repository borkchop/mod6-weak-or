# Dec 19 (cont.): Theorem A in Lean, and the mod-M code probe f_M(N)

## 1. Theorem A (code-weight BBR) is Lean-checked

File: `Mod6WeakOR/CodeWeight.lean` (namespace `Mod6Statements.CodeWeight`).
The file has 0 sorries. `#print axioms` (now in `Mod6WeakOR/Axioms.lean`) gives
`[propext, Classical.choice, Quot.sound]` for both theorems below. The full `lake build` passes.

Set-up: there are columns `T : Fin s → Finset (Fin M)`. For `V ⊆ Fin M`, the codeword is
`i ↦ |T i ∩ V| mod 2`, and `codeWeight T V` is its Hamming weight.

* `theoremA T k r`: assume no nonempty `V` has `2^k·3^r ∣ codeWeight T V`. Then:
  * `codePoly2 T k : Poly (ZMod 2) (Fin M) (2^k - 1)` has degree ≤ 2^k − 1. This is part
    of its type.
  * `codeB3 T r` is a ZMod 3 combination of characters `chi u` with
    `u ∈ charFamily T (3^r - 1)`. These are the sums of at most 3^r − 1 columns.
  * `codeB3 T r ∅ = 1`.
  * `codeB3 T r V = 0` whenever `V ≠ ∅` and `eval (codePoly2 T k) V = 0`.
* `theoremA_sparse`: the same statement, with the explicit sparsity bound
  `|U| ≤ ∑_{j < 3^r} C(s, j)` on the character support.

Proof route:
* q is built from `e_{2^j}` of the codeword, through `prodList`/`codeSym` and
  `deg_succ_two`.
* b is the product of `1 − e_{3^j}(y)^2`. The ternary bits are `ybit`, and
  `y_i = chi(T_i) − chi(0)` over F₃.
* `CharComb` is closed under `+`, scalar multiplication and `*`. Products of characters use
  `colSum_symmDiff`.
* Both sides use Lucas' theorem through `choose_digit_zmod`, `dvd_two_pow_iff_digits` and
  `dvd_three_pow_iff_digits`, all from `CoupledEquiv`.
* The case `T i = {i}` is the BBR period family.

## 2. The mod-M code question

The question: does any binary [s, N] code have N ≥ M with no nonzero codeword weight
divisible by M?

**Answer: yes, whenever 3 | M, so "N ≤ M − 1" is false in general.**
* The simplex code S_K has every nonzero weight equal to 2^{K−1}, which 3 never divides. So
  for M = 2^k·3^r with r ≥ 1, S_K is an [2^K − 1, K] code avoiding Mℤ for every K.
* What matters is therefore the minimum length f_M(N).

Paper-level facts (not yet in Lean):

* **M = 2^k: N ≤ 2^k − 1 is TRUE.** If no x ≠ 0 has 2^k | w(x), then q = `codePoly2` has
  zero set exactly {0}. Over F₂ that forces q = 1 + δ₀, so N = deg q ≤ 2^k − 1. With r = 0,
  this is Theorem A plus the standard degree-of-δ₀ fact.
* **Exponential lower bound.**
  * Setting: let W be a subspace on which every weight is ≡ 0 (mod 2^k), and let D = dim W.
  * Under the hypothesis, `codeB3` restricted to W equals δ₀^W.
  * δ₀^W has all 2^D of its F₃ Fourier coefficients nonzero, because |W| is invertible
    mod 3.
  * Hence ∑_{j<3^r} C(s, j) ≥ 2^D.
  * Values of D:
    * k = 0: D = N.
    * k = 1: D ≥ N − 1 (the even subcode).
    * k = 2: D ≥ ⌊(N−2)/2⌋, a totally singular subspace of the quadratic form w/2 mod 2 on
      the even subcode.
  * So for fixed M, f_M(N) ≥ 2^{Ω(N)} when k ≤ 2.
  * Any code fed into Theorem A therefore pays sparsity R ≥ 2^{D}.
  * For M = 2·3^r, the identity code (N = M − 1, R = 2^{N−1}) already meets the bound.
* **Reduction.** The condition depends only on the even-weight subcode. For s < 3M it reads
  "no codeword of weight M or 2M".

### Results by M

| M | N | lower bound on f_M(N) | upper bound | how |
|---|---|---|---|---|
| 6 | 6 | 13 | 13 | SAT (UNSAT t ≤ 6, SAT t = 7) — exact |
| 6 | 7 | 14 | 14 | SAT — exact |
| 12 | 12 | **18** | **34** | SAT UNSAT for lengths ≤ 17 (length 18 timed out at 3000 s); construction below |
| 18 | 18 | 19 (Fourier bound) | 265 | I_10 ⊕ S_8 (2^7 ≡ 2 mod 18) |
| 24 | 24 | 25 (trivial: the identity alone tops out at 23) | 1037 | I_14 ⊕ S_10 (2^9 ≡ 8 mod 24) |
| 36 | 36 | 37 | 538 | I_27 ⊕ S_9 (2^8 ≡ 4 mod 36) |

Why I_a ⊕ S_K works: the weights are j ∈ [1, a] and 2^{K−1} + j with j ∈ [0, a]. If
r = 2^{K−1} mod M and r + a ≤ M − 1, no weight is ≡ 0 mod M.

**New M = 12 record: f_12(12) ≤ 34.** The code is I_7 ⊕ (S_5 punctured at {p₁, p₂, p₁+p₂, p₄}).
* No x can be 1 on all three of p₁, p₂, p₁+p₂. So the punctured simplex is a [27, 5] code with
  weights in [13, 16].
* The direct sum has weights in [1, 7] ∪ [13, 23].
* Verified by brute force over all 4096 codewords: `construct_modM.py`.
* The **banded ILP** (`band_ilp.py`) treats the family I_a ⊕ C with all weights of C in
  [M+1, 2M−1−a].
  * It finds this code as optimal for M = 12.
  * For dim C = 3 and 4 the band is infeasible.
* Griesmer heuristic: in the band [13, 23], every k gives ≥ 34. So beating 34 needs weights
  in both [1, 11] and [13, 23].

**Structured searches that found nothing for M = 12, N = 12** (all exhaustive within the
family):
* Cyclic codes, n ≤ 45, any dimension ≥ 12 followed by shortening (`cyclic_modM.py`).
* [I₁₂ | T] with T a union of Z₁₂-orbits, length ≤ 60 and ≤ 4 full orbits
  (`orbit_modM.c`, 10¹⁰ nodes).
* Quasi-cyclic seeds [I₁₂ | shifts of r], lengths 18–40 (`qc_modM.c`).
* Simulated annealing (`modM_anneal.c`) fails even at length 38, where solutions exist.

These codes are rare and rigid, which fits the exponential lower bound.

Pending at commit time:
* Banded ILP for M = 18, 24, 36 with dim C ≥ 6. Dim C = 4 and 5 are infeasible for all three.
* Its Griesmer estimate is ≈ M + Griesmer(M+1, k) − k: about 52 for M = 18, 70 for M = 24,
  and 106 for M = 36. That would far improve the simplex bounds above, if achievable.

### Reproduce
```
python3 experiments/primal_probe/modM_sat.py 12 12 0 30          # exact lower bound search
python3 experiments/primal_probe/construct_modM.py                # verifies the 34 and 38 codes
python3 experiments/primal_probe/band_ilp.py 12 12 3 8            # banded ILP
python3 experiments/primal_probe/cyclic_modM.py 12 12 13 45 ./wd  # gcc -O3 -o wd experiments/primal_probe/wd.c
gcc -O3 -o orbit experiments/primal_probe/orbit_modM.c && ./orbit 12 12 48 4
gcc -O3 -o qc experiments/primal_probe/qc_modM.c && ./qc 12 12 26
```
