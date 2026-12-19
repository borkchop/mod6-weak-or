# Dec 19: w = 2 graph cuts mod M = 2^k·3^r

Setup.
- Cut value: `C(S) = Σ_{i∈S} a_i + Σ_{i∈S, j∉S} w_ij`, with `w` symmetric.
- Condition: `C(S) ≢ 0 (mod M)` for every nonempty `S ⊆ [N]`.
- Question: how large can `N` be? Known witnesses reach `N = M+1` at M = 6, 12, 24.

Lean file: `Mod6WeakOR/CutWeakOR.lean`.
- 0 sorries.
- Every theorem below depends only on `[propext, Classical.choice, Quot.sound]` (see `Axioms.lean`).

## 1. The degree theorem (Lean-verified)

`cut_weakORPair`: if `C(S) ≢ 0 (mod 2^k·3^r)` for every nonempty `S`, then there are polynomials `q` and `F` (both `Poly`, zero constant term) with:

- `q : Poly (ZMod 2) (Fin N) (2^k − 1)`, and `q(S) = 0 ↔ 2^k ∣ C(S)`;
- `F : Poly (ZMod 3) (Fin N) (2·(3^r − 1))`, and `F(S) = 0 ↔ 3^r ∣ C(S)`;
- `WeakORPair q F`.

It follows from a general column-code theorem, `colCode_polys` / `colCode_weakORPair`:
- Columns: `T c ⊆ [N]` with `|T c| ≤ w`.
- Weight: the number of columns meeting `S` oddly.
- Degrees: `deg q ≤ 2^k − 1` (independent of `w`, because parity bits are linear over F₂) and `deg F ≤ w·(3^r − 1)`.
- The cut is the column code with `a_i` copies of `{i}` and `w_ij` copies of `{i, j}` for `i < j`. The identity weight = cut is `colWeight_cutCols`, and it needs `w` symmetric.

Construction.
- `q = 1 − Π_{j<k} (1 − C(wt, 2^j))` and `F = 1 − Π_{j<r} (1 − C(wt, 3^j)²)`, where `C(wt, m)` here means the binomial coefficient of the weight (Lucas digits).
- Each binomial `C(wt, m) = Σ_{|A|=m} Π_{c∈A} bit_c` is a polynomial of degree `m·deg(bit)`.
- Over any ring, `bit_T = Σ_{∅≠s⊆T} (−2)^{|s|−1} x^s`. Over F₂ this is linear; over F₃ every coefficient is 1.

**Witness check (Lean, `decide +kernel`).** `cut_witness_six`:
- `a = (0,0,1,1,1,1,1)`.
- `w = 1` inside `{0,1}`, `2` inside `{2..6}`, `2` across.
- All 127 nonempty `S` have `C(S) ≢ 0 (mod 6)`.
- The result is a weak-OR pair on 7 points with `deg q ≤ 1` and `deg F ≤ 4`.

## 2. Caps on N

### Lean-verified

| case | cap | theorem | sharp? |
|---|---|---|---|
| `M = 2^k` | `N ≤ M − 1` | `cut_card_le_of_r_zero` | yes (`a_i = 1`, `w = 0`) |
| `M = 3^r` | `N ≤ 2(M − 1)` | `cut_card_le_of_k_zero` | yes at M = 3 (`cut_exact_three`: N = 4 = M+1) |
| `M = 2·3^r` | `N ≤ 4(3^r−1)+1 = 2M − 3` | `cut_card_le_k_one` | open; **M = 6: N ≤ 9** |
| ρ-block cut (a, w constant on blocks) | `N ≤ ρ(M − 1)` | `cut_card_le_blocks` | 2-block: N ≤ 2M − 2 |

**Proof of the k = 1 cap.**
- `C mod 2` is linear: `C(S) ≡ Σ_{i∈S} b_i`, with `b_i = C({i}) mod 2` (`colWeight_zmod2`).
- Let `A = {b_i = 0}` and `B = {b_i = 1}`.
- On every `S` with `|S ∩ B|` even, `2 ∣ C(S)`. So `1 − F` is the indicator of `∅` there, with degree `2(3^r − 1)`.
- A new mixed even-cube lemma (`card_add_half_le_of_mixed_indicator`) gives `|A| + ⌊|B|/2⌋ ≤ 2(3^r − 1)`.

**Where an M = 6 witness could hide** (all Lean-backed):
- Only `N ∈ {8, 9}` remain open.
- From `|A| + ⌊|B|/2⌋ ≤ 4`:
  - `N = 9` forces `A = ∅`, i.e. every `C({i})` is odd.
  - `N = 8` allows at most one vertex with `C({i})` even.
- By CRT the problem splits exactly into a mod-2 part and a mod-3 part. `M = 6` is equivalent to: a set `B` of "odd" vertices, plus a quadratic `g` over F₃ in N variables, such that `g(S) ≠ 0` for every nonempty `S` with `|S ∩ B|` even.
  - `C mod 2` is an arbitrary linear form.
  - `C mod 3` is an arbitrary quadratic: `w_ij ≡ γ_ij` and `a_i ≡ β_i − W_i`, since `−2 ≡ 1`.
- The known N = 7 witness has `B` = all 7 vertices.
- So the CP-SAT run at M = 6, N = 8 can be restricted to `|A| ≤ 1`, and N = 9 to `A = ∅`.

### N = O(M^{3/2}) for every M (now Lean-checked: `WLocalCaps.lean`, `cut_sqrt_cap`; see `dec19_w_local_caps.md`)

**Block lemma.** For disjoint blocks `B_1..B_m`, `C(∪_{s∈Z} B_s)` is again a column code in the block indicator `z`, with columns `T'_c = {s : |T_c ∩ B_s| odd}` and `|T'_c| ≤ |T_c| ≤ 2`. So the Lean caps apply on block cubes.

**Method A (blocks that kill 2^k).**
- Need `m = 2(3^r−1)+1` disjoint blocks with `2^k ∣ C(B_s)` and `2^{k−1} ∣ w(B_s, B_t)`. Then `C ≡ 0 (mod 2^k)` on the whole block cube, and the F₃ cap on the cube is violated.
- Choose the blocks greedily. Block t is a nonempty common zero of one `2^k`-condition (F₂ degree `2^k − 1`) and `t − 1` linear `2^{k−1}`-conditions (degree `2^{k−1} − 1` each).
- So `(2^k − 1) + (t−1)(2^{k−1} − 1) + 1` spare points suffice for block t.
- Total: `N ≤ m·2^k + (2^{k−1} − 1)·m(m−1)/2 − 1`.

**Method B (blocks that kill 3^r).**
- Need `2^k` blocks with `3^r ∣ C(B_s)` and `3^r ∣ w(B_s, B_t)`. Then the F₂ cap is violated.
- Block t costs `(t+1)(3^r − 1) + 1` points.
- Total: `N ≤ (3^r − 1)·2^{k−1}(2^k + 3) + 2^k − 1`.

**Asymptotics.**
- Method A is about `2M + M·3^r` and Method B about `M·2^{k−1}`.
- Since `min(3^r, 2^{k−1}) ≤ √(M/2)`, we get **N ≤ M·√(M/2) + O(M)**.
- In degree terms (`d ≈ max(2^k, 2·3^r) ≥ √(2M)`), w = 2 cuts give `N = O(d³)`. So the whole w = 2 family stays polynomial in d. It can never beat BBR by more than a polynomial factor, and it is not a primal-lemma counterexample.

| M | k, r | best proven cap | witness | open window |
|---|---|---|---|---|
| 6 | 1,1 | 9 (Lean) | 7 | 8–9 |
| 12 | 2,1 | 29 (A) | 13 | 14–29 |
| 18 | 1,2 | 33 (Lean) | 2-block ≥ 19? | ≤ 33 |
| 24 | 3,1 | 69 (A) | 25 | 26–69 |
| 36 | 2,2 | 115 (B) | ? | ≤ 115 |
| 48 | 4,1 | 149 (A) | ? | ≤ 149 |

## 3. Why N ≤ M+1 is not provable by these methods: the exact gap

1. **Degrees alone cannot do it.**
   - `(q, F)` is just a weak-OR pair with degrees `(2^k − 1, 2(3^r − 1))`.
   - Generic weak-OR pairs of comparable degrees reach N ≈ 2^t·3^t (the period construction).
   - A cap of the form N ≤ poly(M) proved from degrees alone would be a polynomial weak-OR lower bound, i.e. the North Star itself.
   - Any proof of N = O(M) must use the cut structure. The block lemma is the only such tool here: unions of disjoint blocks preserve column size ≤ 2.
2. **Where the block method loses.**
   - Each new block must also make all t − 1 earlier cross-weights `w(B, B_s)` vanish mod `3^r` (or mod `2^{k−1}`).
   - That costs about `t·3^r` (or `t·2^{k−1}`) points per block. The Σt is what turns O(M) into O(M^{3/2}).
   - The loss disappears when cross-weights vanish for free. Example: a set of twins (same `a`, same row of `w`) of size `M` is already a zero set. This is `cut_card_le_blocks`: a cut with ρ twin classes has `N ≤ ρ(M − 1)`.
3. **Hence a witness with N ≫ M+1 must have many vertex types.**
   - It needs at least `N/(M − 1)` twin classes.
   - Its cross-weight matrix (mod `3^r` and mod `2^{k−1}`) must be far from low rank: few twin pairs and few cheap orthogonal blocks.
   - 2-block witnesses (ρ = 2) are capped at `2M − 2` by Lean. The exhaustive 2-block search gives exactly M+1 at M = 3, 6, 9 (`experiments/primal_probe/w2_blocks.py`) and at M = 6, 12 (Dan's run).
   - **The open region is high-rank weight matrices with N in `(M+1, O(M^{3/2})]`.** At M = 6 that is just N ∈ {8, 9} with `|A| ≤ 1`.
4. **The k = 0 case is no counterexample yet.** At M = 9 the Lean cap is 16, and the 2-block maximum is 10 = M+1.

## Files

- `Mod6WeakOR/CutWeakOR.lean`: everything in §1 and the Lean rows of §2.
- `Mod6WeakOR.lean` and `Mod6WeakOR/Axioms.lean`: import the new file and audit its axioms.
