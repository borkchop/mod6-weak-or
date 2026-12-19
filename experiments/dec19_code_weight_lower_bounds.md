# Code-weight lower bounds: `M = 2^k` sharp, `k ≤ 2` exponential, `k = 3` gap

Lean file: `Mod6WeakOR/CodeWeightLower.lean` (namespace `Mod6Statements.CodeWeight`).
It has 0 sorries. Every theorem below is listed in `Mod6WeakOR/Axioms.lean` and depends only on
`[propext, Classical.choice, Quot.sound]`.

**Notation.** In Lean the message length is `M` (the note's `N`), and the modulus is `2^k·3^r`.
The columns are `T : Fin s → Finset (Fin M)`. The hypothesis `hT` says that no nonempty message
`V` has `2^k·3^r ∣ codeWeight T V`. A full-rank binary `[s, M]` code is exactly such a `T` with
`hT`, since `hT` forces injectivity.

## Lean-checked results

| theorem | statement |
|---|---|
| `charComb_delta_card` | Suppose an F₃ combination of characters `chi u`, `u ∈ U`, equals the indicator of 0 on (the supports of) a subspace `W`. Then `2^{dim W} ≤ \|U\|`. This is the uncertainty step. Every functional on `W` is hit, because `∑_w δ₀(w) chi_{u₀}(w) = 1` while orthogonality kills every `u` that misses `u₀` on `W`. |
| `codeWeight_subspace_bound` (Lemma L) | Suppose every message in `W` has codeword weight divisible by `2^k`. Then `2^{dim W} ≤ ∑_{j<3^r} C(s,j)`. It combines `theoremA_sparse` with the step above. |
| `codeWeight_cohenTal` | For all `k`: `∃ m, M ≤ m + cwSum (2^k−1) m ∧ 2^m ≤ ∑_{j<3^r} C(s,j)`. Here `cohen_tal_general` is applied to `codePoly2`. |
| **`pow_two_sharp`** (item 1) | If no nonzero weight is divisible by `2^k`, then `M ≤ 2^k − 1`. The identity code `I_{2^k−1}` shows this is sharp. |
| `lower_k_zero` | `k = 0`: `2^M ≤ ∑_{j<3^r} C(s,j)`. |
| `lower_k_le_one` | `k ≤ 1` (M = 6, 18, 54, …): `2^{M−1} ≤ ∑_{j<3^r} C(s,j)`. The identity code with `M = 2·3^r − 1` attains equality. |
| `exists_doublyEven` | Some subspace of dimension ≥ `(M−1)/2 − 1` has all weights divisible by 4. It is a Witt-isotropic subspace of the form `wt/2 mod 2` on the even subcode, whose polar form is `∑ᵢ cᵢ(x)cᵢ(y)`. |
| **`lower_k_le_two`**, **`lower_k_le_two_explicit`** (item 2) | `k ≤ 2` (`8 ∤` modulus: 6, 12, 18, 36, …): `2^{(M−1)/2−1} ≤ ∑_{j<3^r} C(s,j) ≤ (s+1)^{3^r−1}`. So `s + 1 ≥ 2^{((M−1)/2−1)/(3^r−1)}`, which is exponential in `M` for a fixed modulus. |
| `exists_triplyEven` | Some subspace of dimension ≥ `√((M−1)/2−1)/2 − 1` has all weights divisible by 8. On the doubly-even subspace, `wt/4 mod 2` satisfies `g(x+y) = g(x) + g(y) + ov(x,y)/2`, and `ov/2` is additive up to the trilinear term `∑ xᵢx′ᵢyᵢ`. So `g` has degree ≤ 3 (`degLE_quarterForm`). It is transported along a basis, and then the `√N` Cohen–Tal argument (`degLE3_zero_subspace_sqrt`) is applied. |
| **`lower_k_le_three`**, **`lower_k_le_three_explicit`** (item 3) | `k ≤ 3` (M = 24, 72, …): `2^{√((M−1)/2−1)/2−1} ≤ (s+1)^{3^r−1}`. So `f_24(N) ≥ 2^{Ω(√N)}`. |

Correction to `dec19_theoremA_modM_codes.md`: for `k = 2`, `codePoly2` is cubic (degree 3), not
quadratic. The exponential bound goes through the even subcode (a linear condition) and then
Witt on `wt/2`. It does not use the quadratic coordinate theorem.

Why the divisibility chain beats the one-shot bound: `codeWeight_cohenTal` with `k = 3` treats
`q` as a single degree-7 polynomial, which only gives `m ≈ M^{1/6}`. The chain peels one
binary digit at a time, using degrees 1, then 2, then 3. This is Ward's degree drop, made explicit.

## Item 3: is the `k = 3` bound matching? No — the gap is genuine (paper analysis)

* **The `√N` exponent is the limit of every zero-subspace argument.**
  * Claim: every cubic `g` on `F₂^n` with `g(0) = 0` is `wt/4 mod 2` of some doubly-even code
    of length `O(n³)`.
  * Proof sketch: a simplex block on a 3-dim subspace `U = ⟨u₁,u₂,u₃⟩` adds
    `4·OR(u₁·x, u₂·x, u₃·x)` to the weight. Two copies of a 2-dim block add `4·OR(a, b)`. Four
    copies of a column add `4a`. Mod 2,
    `abc = OR(a,b,c) + OR(a,b) + OR(b,c) + OR(a,c) + a + b + c`. So `4g mod 8` is a sum of
    such blocks.
  * A uniformly random cubic has no zero subspace of dimension `m > √(6n) + O(1)`. The
    expected number is at most `2^{mn − C(m,3) − C(m,2) − m}`.
  * So triply-even subspaces can have dimension `Θ(√N)`. Lemma L with any subspace argument
    therefore cannot beat `2^{Θ(√N)}` at `k = 3`. These witness codes need not avoid `24ℤ`;
    they only show where the method stops.
* **Upper side.** The best `f_24(N)` construction I know is `2^{Θ(N)}`: simplex, and I_a ⊕ S_K
  with `2^{K−1} mod 24 ∈ {8, 16}`. So the exponents are `√N` (lower) against `N` (upper).
  The Grok agent is searching for constructions.
* **What closing the gap needs.**
  * Take a doubly-even code built from the blocks above, with block-count function `h`. Its
    weight is `4h`, and it avoids `24ℤ` iff `h ≢ 0 (mod 6)` for all `x ≠ 0`.
  * In F₃ terms, `b = 1 − h²` must vanish on `Z(g) ∖ 0`, where `g = h mod 2` is cubic.
  * That is the **cubic case of the primal question** (μ₃ for a degree-3 `q`), not something
    CW/Cohen–Tal can settle. Improving `2^{Ω(√N)}` needs a genuinely non-subspace argument.
    Matching it needs a sparse-`b` construction for a cubic with small zero subspaces.
* **Consequence for the frame "M growing with N is the only route past BBR".**
  * In the primal-lemma regime (`d = deg q = O(log N)`, target `μ₃ ≥ 2^{ω(d²)}`), fixed-`k`
    codes are never counterexamples.
  * For `k ≤ 2`, Lemma L gives `2^{Ω(N)}`. For `k = 3` it gives `2^{Ω(√N)}`. For any fixed `k`,
    iterating the chain (Cohen–Tal of degree `j+1` on the `2^j`-divisible subspace) gives
    `2^{N^{c_k}}`. All of these dwarf `2^{O(d²)}` once `d` is constant.
  * A code-based counterexample needs `2^k ≈ d → ∞`, with every `2^k`-divisible subspace of
    dimension `O(d²)`.
  * In that regime the iterated chain bound decays: `N^{1/(k−1)!}` with `k ≈ log log N` is
    `o(1)`. So the subspace method gives nothing there, and the regime is wide open.
  * So yes: past `k = 3` the only live code route has the modulus growing with `N`. At `k = 3`
    itself the gap (`√N` vs `N` in the exponent) is real, and it is equivalent in difficulty to
    the cubic primal question.

## Reproduce
```
lake build Mod6WeakOR.CodeWeightLower
lake build   # Axioms.lean prints the axiom audit for every theorem above
```
