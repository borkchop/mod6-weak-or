# Dec 19, 2026 (session 2): degree-2 lift test and code-weight witnesses

This note covers the two items of the Dec 19 attack plan:

1. a test of whether the bent-quadratic witnesses lift from N = 8 to N = 10, and
2. a direct primal look at Muse's missing lemma.

**Status.** Nothing here has been checked in Lean. Sections 1, 2 and 5 are
computational results. Sections 3 and 4 are paper proofs, spot-checked by
brute force only. Scripts and witnesses are in `experiments/primal_probe/`.

Notation is as in the paper (§ "The open frontier in circulant form"):

* `q` is a polynomial over F_2 with `q(0) = 0`.
* `b : F_2^N -> F_3` has `b(0) != 0` and vanishes on `Z(q) \ {0}`.
* `R_3(b)` is the number of nonzero coefficients of the F_3 Walsh–Hadamard
  transform of `b`.
* `mu_3(abar)` is the least `R_3(b)` over all such `b`.

## 1. Degree-2 lift test (bent `q = x0x1 + x2x3 + ...`)

Each witness file has been re-verified by `verify.py`, an independent
Python evaluation of `b` from its Fourier coefficients.

| N | `2^dimW(a)` (dual bound) | best witness | how found | ratio to dual |
|---|---|---|---|---|
| 4 | 4 | **4** | exact enumeration (3^7 candidates) | 1 |
| 6 | 8 | **8** | ISD; also equals the paper's exact value | 1 |
| 8 | 16 | **31** | Lee–Brickell ISD, p = 2: 120/120 independent seeds reach 31, none lower | 1.94 |
| 10 | 32 | **≤ 124** | product `b_8 ⊗ δ_00` (table below) | ≤ 3.9 |

Other N = 10 attempts, none of which beat 124:

| method | best |
|---|---|
| plain ISD, 4 × 15 min | 282 (worse than the trivial `2^(N-2) = 256`) |
| block-cyclic `Z_5`-invariant ISD | 156 |
| `GF(32)^2` torus-invariant ISD | 218 |
| pool ISD on `Σ_8 × F_2^2`, `Σ_8` the union of up to 10 N = 8 witnesses (pools up to 732 characters) | 124 |
| large-neighbourhood search from 124 and from 156 (hundreds of rounds) | no improvement |

The large-neighbourhood search also could not improve the non-optimal
cyclic witness 156. So its failure to improve 124 is **weak** evidence.

**Verdict: inconclusive at N = 10, but no lift was found.** At N = 10 we
know `32 <= mu_3 <= 124`. Every lifting scheme tried returned the product
bound, which is 4× per added hyperbolic block. That is the growth rate of
the trivial subspace bound `2^(N - dimW(abar))`, not of the dual bound
(2× per block).

The values at N = 6, 8, 10 (8, 31, at most 124) are consistent with `mu_3 ≈ 2^(N-3)`. They do not
show `mu_3 = O(2^dimW(a))`.

Note: for bent `q`, the brief's criterion `mu_3 <= 2^O(dimW(a))` holds
trivially, because `dimW(a) = N/2` and `mu_3 <= 2^(N-2)`. The real question
is whether `mu_3 / 2^dimW(a)` stays bounded. So far it reads 1, 1, 1.94,
then at most 3.9.

## 2. Structure of the exact N = 6 optimum: a code with weights mod 12

The weight-8 witness has all coefficients equal to 1 on 8 characters
`T_1..T_8`. Since `chi_T(x) = 1 + [T.x = 1]` in F_3,

```
b(x) = 8 + wt(Lx) = 2 + wt(Lx)  (mod 3),   L x = (T_i . x)_i .
```

The image of `L` is the [8,6] code `Y = {y : |y| even, |y ∩ u| even}` with
`|u| = 3`. Its weight distribution is 1, 13, 35, 15 at weights 0, 2, 4, 6.

* On an even code, `wt/2 mod 2` is a quadratic form. Here it is bent, and
  `Z(q) \ {0}` is exactly the 35 words of weight 4.
* `4 ≡ 1 (mod 3)`, so `b = 2 + wt` vanishes there.
* Weight 8 does not occur, because `1 ∉ Y`.

So the quadratic `q` and the ternary `b` are both read off one binary code:
`q` from the weights mod 4, `b` from the weights mod 3. The same witness
also appears as the `GF(8)^2` torus+Frobenius-invariant optimum: the
constant term plus one orbit of size 7, a Kloosterman-type sum.

## 3. Theorem A (paper proof): BBR from any binary linear code

Let `L : F_2^N -> F_2^s` be linear with columns `T_1..T_s`, and write
`w(x) = wt(Lx)`. Let `k, r >= 1` and `M = 2^k 3^r`. Assume no `x != 0`
has `M | w(x)`. Define

```
q(x) = 1 - prod_{j<k} (1 - e_{2^j}(Lx))        over F_2,
b(x) =     prod_{j<r} (1 - e_{3^j}(Lx)^2)      over F_3,
```

where `e_t` is the elementary symmetric polynomial. Then:

* `q(0) = 0` and `deg_F2 q <= 2^k - 1`.
* `b(0) = 1`, and `b` vanishes on `Z(q) \ {0}`.
* `R_3(b) <= sum_{j < 3^r} binom(s, j)`.
* If moreover every `x != 0` with `2^k | w(x)` has `w(x) ≡ rho (mod 3)` for
  one fixed `rho != 0`, then `b = w - rho` works with `R_3(b) <= s + 1`.

*Proof.* By Lucas' theorem, `e_t(y) ≡ binom(|y|, t) (mod p)`, and
`binom(w, p^j) mod p` is the j-th base-p digit of `w`.

Hence `q(x) = 0` iff `2^k | w(x)`, and `b(x) = [3^r | w(x)]`, using
`1 - t^2 = [t = 0]` in F_3. The vanishing statement is then exactly the
hypothesis `M ∤ w(x)` for `x != 0`.

Degree: `e_{2^j}(Lx)` has degree `2^j` in `x` because `Lx` is linear, so
`q` has degree at most `sum_{j<k} 2^j = 2^k - 1`.

Sparsity: in F_3, `[T_i . x = 1] = chi_{T_i}(x) - 1`. So a monomial `y_U`
expands into characters `chi_{sum_{i ∈ V} T_i}` with `V ⊆ U`. After
multilinear reduction, `b` has degree `sum_j 2·3^j = 3^r - 1` in `y`, which
gives the sparsity bound. □

* BBR is the case `L = id` with `s = N < M`.
* §2 is the single-residue case with `k = 2`, `rho = 1` on the [8,6] code.
* `thmA_check.py` checks the theorem by brute force on both:
  * BBR at N = 11, `k = 2`, `r = 1`: `deg q = 3`, `R_3 = 67 = 1 + 11 + 55`.
  * The [8,6] code: `deg q = 2`, `R_3 = 8`.

**Consequence (a necessary special case of Muse's lemma).** If Muse's lemma
holds, then every binary linear [s, N] code with no nonzero weight divisible
by `2^k 3^r` and `2^k = O(log N)` must have

```
3^r · log s = ω(log^2 N).
```

For `r = 1` this means length `s >= 2^{ω(log^2 N)}`. In the other direction,
a code family with `2^k = O(log N)` and `3^r log s = O(log^2 N)` would
refute Muse's lemma, with `q` of degree `O(log N)`.

This is the cleanest concrete home for counterexamples, and any proof must
cover it.

Small-scale check (`dmsearch.py`, greedy random): for `M = 12` and every
length `s <= 30`, no code of dimension above 11 was found. 11 is what the
identity (BBR) gives. For `s = 12, 13` the value 11 is optimal by a direct
argument.

## 4. Proposition B (paper proof): Ward-type degree drop

Let `V` be a subspace on which `2^j | w`. Then `x ↦ (w(x)/2^j) mod 2` is an
F_2-polynomial of degree at most `j + 1` on `V`. In general the binary digit
`j` of `w` only has degree at most `2^j`.

*Proof.* For codewords `c_i`, inclusion–exclusion gives

```
wt(sum_{i ∈ A} c_i) = sum_{∅ ≠ U ⊆ A} (-2)^{|U|-1} wt(prod_{i∈U} c_i).
```

Dividing by `2^j` gives an integer-valued multilinear polynomial in the
message bits. Its coefficients are therefore integers, and every term with
`|U| >= j + 2` is even. □

So in Theorem A, `Z(q)` contains the iterated `2^k`-divisible subcode
`V_k`:

* `V_1` has dimension at least `N - 1`.
* `V_2` has dimension about `N/2` (zeros of a quadratic form).
* In general `dim V_{j+1} ≳ (dim V_j)^{1/j}` (zeros of a degree-`(j+1)` form).

The dual bound then forces `R_3(b) >= 2^{dim V_k}`. That rules the
construction out for constant `k`, for example `k = 2` gives
`2^{(N-3)/2} <= sum_{j<3^r} binom(s, j)`. But the compounded bound
`N^{1/(k-1)!}` is already O(1) at `deg q = (log N)^{o(1)}`.

So the code family is **not** excluded by subspace arguments in the
`deg q = Θ(log N)` regime. A proof of Muse's lemma has to beat the dual
bound on these codes too.

## 5. Ruled out in this session (do not repeat)

* **Plain ISD at N >= 10.** Codewords of the target weight are found with
  probability about `2^-117` each at N = 10 (n = 1024, K = 497, w = 124).
  ISD settles at weight about 280.
* **Invariant witnesses.** Restricting to symmetric witnesses roughly
  doubles the weight:
  * torus-invariant: 61 at N = 8 (versus 31), 218 at N = 10;
  * block-cyclic: 61 at N = 8, 156 at N = 10;
  * torus+Frobenius: 106 at N = 8.
* **Pool and large-neighbourhood search.** They cannot improve even the
  non-optimal 156, so their failures carry little information.

## Next targets

1. **Bent at N = 10.** Decide whether some witness has weight below 124
   (the 4× per-block product). Needs a better exact method than ISD, for
   example a SAT or ILP formulation over a `2^a`-order symmetry group.
2. **Code lemma.**
   * Either construct [s, N] codes avoiding weights divisible by `2^k 3^r`
     with `N >> 2^k 3^r` and `s = poly(N)`, which would refute Muse;
   * or prove a super-polynomial length bound for `2^k = Θ(log N)`, a
     special case of Muse.
3. **Lean.**
   * Theorem A is self-contained: Lucas' theorem plus multilinear degree
     bookkeeping.
   * Proposition B needs multilinear polynomials over Z.
   * Neither has been started.

## Reproduce

From `experiments/primal_probe`:

```
gcc -O3 -march=native isd.c -o isd
python3 qgen.py bent 8 > bent8.tt
./isd 8 bent8.tt 400 1 > w.txt
python3 verify.py 8 bent8.tt w.txt
python3 thmA_check.py
python3 orbsearch.py 5 0 400
python3 bent_cyc.py 10 150 cyc
```

* The `orbsearch.py` call is the torus-invariant search at N = 10.
* The `bent_cyc.py` call is the block-cyclic search at N = 10.
* `witnesses/bent10_product124.txt` is the N = 8 witness `s1` tensored with
  `δ_00` on the new block.
