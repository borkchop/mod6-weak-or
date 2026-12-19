# Dec 19: greedy-block caps for w-local codes (w = 2, 3, general w)

Lean file: `Mod6WeakOR/WLocalCaps.lean`.
- 0 sorries.
- Every theorem depends only on `[propext, Classical.choice, Quot.sound]` (see `Axioms.lean`).
- It builds on `CutWeakOR.lean`.

Setup.
- A **w-local code** has columns `T_c ⊆ [N]` with `|T_c| ≤ w`.
- Its weight `wt(V)` is the number of columns meeting `V` oddly.
- Hypothesis: `wt(V) ≢ 0 (mod M)` for all nonempty `V`, where `M = 2^k·3^r`.
- Graph cuts are the case w = 2 (`colWeight_cutCols`).

## The argument

**1. Block lemma** (`colWeight_blockCols`, `blockCols_card_le`).
- On unions of disjoint blocks, `wt` is again a w-local code in the block indicator.
- Column `c` becomes `{s : |T_c ∩ B_s| odd}`.

**2. Step identity** (`weight_step`, exact over ℤ). Let `U = ⋃_{s∈Z} B_s`, and let `V` be disjoint from the earlier blocks. Then

    wt(U ∪ V) = wt(U) + Σ_{Σ ⊆ Z} (−2)^{|Σ|} · W_Σ(V),

where `W_Σ(V)` = #{columns meeting every block of Σ oddly and meeting V oddly}. On fresh points, `W_Σ` is a (w − |Σ|)-local code (`subCols_card_le`), and it vanishes when |Σ| ≥ w.

**3. Greedy blocks** (`greedy_blocks`).
- A new block `V` keeps `M' ∣ wt` on the whole block cube if `M' ∣ 2^{|Σ|}·W_Σ(V)` for every Σ among the earlier blocks.
- Each such condition is the zero set of a Lucas-digit polynomial:
  - over F₃, degree `(w − |Σ|)(3^r − 1)`;
  - over F₂, degree `2^{k−|Σ|} − 1`.
- So a good block exists inside any `deg_t + 1` fresh points (`stepB`, `stepA`).

**4. Two methods.**
- **B** (`colCode_card_lt_B`): build `2^k` blocks killing `3^r`. The 2-power cap (`N ≤ 2^k − 1`, any w) then fails on the block cube:

      N < Σ_{t<2^k} (degB(t) + 1),   degB(t) = Σ_{j<w} C(t,j)(w−j)(3^r − 1).

- **A** (`colCode_card_lt_A`): build `w(3^r−1)+1` blocks killing `2^k`. The 3-power cap (`N ≤ w(3^r − 1)`) then fails:

      N < Σ_{t ≤ w(3^r−1)} (degA(t) + 1),   degA(t) = Σ_{j<min(w,k+1)} C(t,j)(2^{k−j} − 1).

## Results (all Lean-verified)

| theorem | statement |
|---|---|
| `colCode_card_lt_B'` | `N < w·3^r·2^{kw}` |
| `colCode_card_lt_A'` | `N < 2^k·(w·3^r)^w` |
| **`colCode_poly_cap`** | **`N² < w^{2w}·M^{w+1}`, i.e. `N < w^w·M^{(w+1)/2}`** |
| `colCode_two_sqrt_cap`, **`cut_sqrt_cap`** | w = 2, k ≥ 1: `N < M·s + 2M` with `2s² ≤ M`, i.e. **`N < M·√(M/2) + 2M`** |
| `cut_poly_cap` | cuts: `N² < 16·M³` |
| `colCode_card_le_k_one` (earlier file) | any w, k = 1: `N ≤ 2w(3^r − 1) + 1` |

So **c_w = (w+1)/2**: `c_2 = 3/2`, `c_3 = 2`, `c_4 = 5/2`.

**Consequence for the North Star.**
- In a w-local Theorem A code, `deg q = 2^k − 1` and `deg F = w(3^r − 1)`.
- So `d := max(deg q, deg F)` satisfies `M ≤ (d+1)²`.
- Hence for constant w: **`N < w^w·(d+1)^{w+1}`, i.e. `d = Ω_w(N^{1/(w+1)})`.**
- A w-local code with bounded w can never beat a polynomial relation between N and d, and growing `2^k` (or `3^r`) alone does not change that.
- Any superpolynomial weak-OR construction from codes needs locality `w → ∞` with N. Since `deg F ≥ 2w` (for r ≥ 1), w must stay ≤ d/2, so the room is `ω(1) ≤ w ≤ d/2`.

## w = 3: where the open window sits

Lower bounds come from Codex's symmetric constructions, `N = 3M − 2^{k+1} − 1`. I re-checked them independently by exhaustive search over symmetric 3-local codes (all-singletons/pairs/triples multiplicities), scanning N downward: 13, 27, 49, 55 at M = 6, 12, 18, 24.

| M | k, r | lower (sym.) | best Lean cap | method | window |
|---|---|---|---|---|---|
| 6 | 1,1 | 13 | **13** | k = 1 cap `2w(3^r−1)+1` | **closed: N = 13** |
| 12 | 2,1 | 27 | 48 | A | **28–48** (tightest open window) |
| 18 | 1,2 | 49 | **49** | k = 1 cap | **closed: N = 49** |
| 24 | 3,1 | 55 | 153 | A | 56–153 |
| 36 | 2,2 | 99 | 227 | B | 100–227 |
| 48 | 4,1 | 111 | 363 | A | 112–363 |
| 54 | 1,3 | 157 (formula) | 157 | k = 1 cap | closed if the symmetric code exists |

- For k = 1, Codex's formula `3M − 5` equals the Lean cap `2·3·(3^r − 1) + 1`, so the w = 3, M = 2·3^r case is solved: `N_max = 3M − 5`.
  - The upper bound is Lean-checked; the matching construction is checked by computer search at M = 6 and 18.
  - More generally for k = 1 and any w, the Lean cap is `wM − 2w + 1`.
- For k ≥ 2 the gap is the greedy loss.
  - Method A pays roughly `C(t, w−1)·2^{k−w+1}` points for block t.
  - Method B pays roughly `C(t, w−1)·3^r`.
  - So the windows grow like `M^{(w+1)/2}` against the linear lower bounds `≈ 3M`.
- The k = 1 cap is tight because the mixed even-cube lemma handles the whole mod-2 layer at once (C mod 2 is linear) rather than greedily. An analogous treatment of the mod-4 layer (C/2 mod 2 restricted to the even cube has F₂-degree 2) is the natural next step to close M = 12.

For comparison (w = 2, Lean caps from these methods): 9, 29, 33, 69, 115, 149 at M = 6, 12, 18, 24, 36, 48.
For w = 4: k = 1 cap `4M − 7` (17 at M = 6), and the A/B caps are 71, 263, 347, 773 at M = 12, 24, 36, 48.
