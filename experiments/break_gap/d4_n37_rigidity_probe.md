# d = 4, N = 37: weight-slice / flip-cascade rigidity probe

Status: exact finite computations (Python stdlib, pysat/CaDiCaL, C), outside Lean.
This ports Codex's `d = 3, N = 28` face argument
(`experiments/break_gap/cegar_d3/BOUND.md` and `bounds.py` on `origin/codex/gated-cegar-d3`, commit `d67e359`)
to the first point past the symmetric d = 4 ceiling. Scripts and logs are in [`d4_n37/`](d4_n37/).

**Verdict.**
* **No escape below 48 flips.** Any valid pair at N = 37 differs from either symmetric seed in
  at least **48** coefficients, with no hypothesis needed. At d = 3 the same per-face machinery
  gives only 14 unconditionally (35 once D ≠ 0 is known). Codex's 72 additionally used two global
  arguments that do not port.
* **The window is not obviously more open.** The face bound does not grow like `d³`. It stays
  linear in N (48 ≈ 1.3·N), and the refinement steps that lifted d = 3 from 70 to 72 lift
  nothing here.
* **The cheap pockets do not exist in structured form.** Every 2-block and 3-block symmetric pair
  at N = 37 is exactly UNSAT. So is every pair invariant under `S₃₃` acting on 33 of the variables
  ("4 free sites + 33"). That family contains every perturbation of the seed supported on 4
  variables, and every perturbation of the 4-set-plus-uniform-outside shape that the cheapest
  pocket suggests. Guided 4-block runs: 6 are UNSAT and 7 hit the 600 s cap. None is SAT.
* **Net: d = 4, N = 37 looks about as rigid as d = 3, N = 28, but it is less proven.** The proven
  local radius is smaller (48 versus 72). That is because the obstructions Codex used to discard
  the cheap faces at d = 3 do not exist at d = 4, not because a pocket was found. All cheap pockets
  are single-label runs of the form "b-derivative 1, q-derivative 0".

## 1. The d = 4 seed (corrects the brief)

An exhaustive search over symmetric pairs (`sym_max.py` logic, redone in `d4_n37/`) gives a
maximum of N = 36 at d = 4. It is attained only by

* `q₀ = e₁ + e₂ + e₃ + e₄` over F₂, with `Q(w) = 0 ⇔ w ≡ 0, 5, 6, 7 (mod 8)`. It is **not**
  `[w mod 8 ≠ 0]`. A degree-4 symmetric F₂ function is `g(bit₀, bit₁) + f·bit₂`, which cannot
  vanish only at `w ≡ 0 (mod 8)`. The best one-zero-residue option is `e₁+e₂+e₃` (zeros at
  `w ≡ 0 (mod 4)`), and with it the best symmetric b reaches only N = 31.
* `b₀ = e₂ + e₃ + e₄` or `b₀' = 2e₂ + e₃ + e₄` over F₃, up to sign. Both have
  `B(w) = 0 ⇔ w ≡ 0, 1 (mod 9)`. Two zero residues mod 9 is the minimum at degree 4.

Common zeros among weights 1…80 are `37, 45, 46, 54, 55, 63, 64, 72`. So:

| N | seed violations |
|--:|:--|
| 37 | unique: `1³⁷` (weight 37 ≡ 5 mod 8, ≡ 1 mod 9) |
| 38 | the 38 points of weight 37 (weight 38 ≡ 2 mod 9 is safe) |

I analyse both b-seeds. Their bounds agree at the minimum.

## 2. Unchanged-side obstructions at d = 4

* **E = 0 (b unchanged) is impossible at exactly N = 37.** Blocks of sizes `1, 9, 9, 9, 9` give
  union weights `{1, 9, 10, 18, 19, 27, 28, 36, 37}`, all ≡ 0 or 1 mod 9. That is a punctured
  5-dimensional block cube inside `Z(b₀)`, so q would need degree 5. This mirrors `1, 9, 9, 9`
  at d = 3, N = 28.
* **D = 0 (q unchanged) is not excluded by block cubes.** Each block needs `Q(nᵢ) = 0`, so
  `nᵢ ≥ 5`, while `b²` has degree 8 and needs 9 blocks: 45 > 37. This is the first structural
  difference from d = 3, where seven 4-sets killed D = 0. Consequently the δ = 0 (b-only) faces
  below must be counted. They cost at least 51 (for `b₀`) and 67 (for `b₀'`), so they do not set
  the minimum.

## 3. Short cascade bound (Codex's first table, generalised)

Take a minimal changed monomial S (|S| = s ≤ 4) with value `(δ, β) = (D, E)(1_S) ≠ (0, 0)`.
Then the first weight `w ≥ s` with `Q(w) + δ ≡ 0` and `B(w) + β ≡ 0` forces at least
`[δ≠0] + [β≠0] + N + 1 − w` flips.

| s | (δ,β)=(1,0) | (1,1) | (1,2) | (0,1) | (0,2) |
|--:|--:|--:|--:|--:|--:|
| `b₀`: 1 | imm. | 36 | 38 | 33 | 34 |
| 2 | 30 | 36 | imm. | 33 | 34 |
| 3 | 30 | 36 | imm. | 33 | 34 |
| 4 | 30 | imm. | **29** (w = 11) | 33 | 34 |
| `b₀'`: 1 | imm. | 38 | 37 | 34 | 32 |
| 2 | 30 | imm. | 37 | 34 | 32 |
| 3 | 30 | 36 | imm. | 34 | 32 |
| 4 | 30 | imm. | **28** (w = 12) | 34 | 32 |

"imm." means the face already violates at `1_S`. The short bound is 28 to 29, against Codex's 25
at d = 3.

## 4. Closed-neighbourhood face bound and tight-case refinement

The method is exactly Codex's. On the face `x_S = 1`, the flips split by how many support sites
lie outside S:

* zero outside sites: cost `[δ≠0] + [β≠0]`;
* one outside site: a label `(aᵥ, bᵥ) ∈ F₂ × F₃`, with cost `cᵥ`;
* two or more outside sites: an edge of the graph.

An independent set must have a **permitted** label histogram, meaning no sub-multiset hits a
common zero within weight ≤ N. Greedy closed-neighbourhood peeling then costs
`C(m,2) + m·cᵥ` per group. Optimising group sizes over the 37 − s outside sites gives the
"raw" bound.

"Refined" bound: for the last group, check whether its label is forced. If it is, test whether a
single flip on the edge vw can repair it (`single_repair`, see below). If no single flip can,
each of the m − 1 edges in that group costs 2.

`single_repair` is generalised to d = 4: the flip on vw may carry up to d − 2 = 2 extra
representatives, and subsets are enumerated by histogram. The code reproduces Codex exactly at
d = 3: raw bounds `77, 83, 70, 75`, the X case going 70 → 72, and Y staying at 71 (it needs
Codex's separate clique argument).

Raw = refined in every cell at d = 4, N = 37 (no tight case is forced). The cheapest
histograms are listed for each cell.

| seed | s | δ | β | face bound | cheapest histogram |
|:--|--:|--:|--:|--:|:--|
| `b₀` | 1 | 1 | 2 | 51 | (0,1)×23 |
| | 2 | 1 | 0 | 49 | (0,1)×22 |
| | 3 | 1 | 1 | 49 | (0,1)×21 |
| | 4 | 1 | 2 | **48** | (0,1)×20 |
| | 3 | 0 | 2 | 51 | (0,1)×17 (1,0)×1 |
| | 2 | 0 | 1 | 52 | (0,1)×18 (1,0)×1 |
| `b₀'` | 1 | 1 | 2 | 51 | (0,1)×23 |
| | 2 | 1 | 0 | 49 | (0,1)×22 |
| | 3 | 1 | 1 | 49 | (0,1)×21 |
| | 4 | 1 | 2 | **48** | (0,1)×20 |
| | 4 | 0 | 2 | 67 | (1,0)×11 |

Every other cell is at least 76 or an immediate violation. The full tables, including N = 38
(minimum 50), are in [`d4_n37/bounds_d4.out`](d4_n37/bounds_d4.out).

### Anatomy of the 48-pocket

Take `s = 4`, `(δ, β) = (1, 2)`, with every outside label equal to (0,1). On the face,
`q = Q(4+u) + 1` and `b = B(4+u) + 2 + u`. Locally this looks like adding e₁ to b, with q's
parity flipped. It first fails at u = 21 (w = 25: Q = 1, B(25) + 2 + 21 ≡ 0). So at most 20
selected vertices fit, and the remaining 13 outside sites must be absorbed by edges at cost
≥ 2 each:

    2 + 20 + 2·13 = 48.

Every cheap cell has this shape: a run of a single b-only label. `single_repair` succeeds for
it, so Codex's forcing step cannot charge extra edges.

## 5. Comparison with d = 3, N = 28

Both columns come from the same generalised code (`bounds_d4.py` also prints the d = 3 tables).

| quantity | d = 3, N = 28 | d = 4, N = 37 |
|:--|--:|--:|
| seed violation at N | unique `1²⁸` | unique `1³⁷` |
| E = 0 killed by block cube | yes, `1+9+9+9` | yes, `1+9+9+9+9` |
| D = 0 killed by block cube | yes, `7 × 4` | **no** (needs 9 blocks ≥ 5) |
| short bound, all faces | 14 | 28 |
| short bound, δ = 1 | 25 | 28 |
| face bound, all faces (unconditional) | **14** | **48** |
| face bound, δ = 1 | 35 (s = 2, q-run (1,0)×19) | 48 |
| face bound, odd s, δ = 1 | 70 → 71/72 refined | 49 (no refinement gain) |
| proven local radius | **72** (with the global D ≠ 0 and pair-graph arguments) | **48** (per-face only) |

Reading:

* **Per face, d = 4 is stiffer.** The unconditional local bound goes 14 → 48, and the b-only
  faces are expensive (≥ 51).
* **Codex's lift to 72 does not port.** At d = 3 the cheap faces were all either δ = 0 (removed
  by the D = 0 obstruction) or even s (removed by the global pair-graph argument
  `D = (1+e₁)G`). At d = 4, cheap δ = 1 pockets occur at **every** s ∈ {1, 2, 3, 4}, and the
  D = 0 obstruction is missing.
* **No `Ω(d³)` growth.** For a single-label run of length k the charge is roughly
  `2 + k + 2(N − s − k)`, which is linear in N. Beating 48 would need new global arguments, not
  more face bookkeeping.

## 6. Escape-pocket tests at N = 37 (exact, structured)

Brute force over `2³⁷` points is out of reach, so I tested orbit-compressed families.

A k-block family consists of `S_{n₁} × … × S_{n_k}`-invariant pairs
`q = Σ a_m Π C(wᵢ, mᵢ)`, `b = Σ c_m Π C(wᵢ, mᵢ)` with |m| ≤ 4. These are genuine degree-≤ 4
polynomials on 37 variables. Validity is decided exactly on the weight grid. Every SAT model is
re-checked on the full grid; none occurred at N = 37.

| family | method | result |
|:--|:--|:--|
| calibration: symmetric N = 36; splits 5+31, 1+9+26 at N = 36; d = 3 1+9+17 | both | SAT |
| calibration: d = 3, 1+9+18 (N = 28) | SAT | UNSAT |
| all 18 two-block splits `a + (37−a)` | `block2.c`: exhaustive over all 2,391,484 b up to sign, q by F₂ elimination | **0 b admit q** (all 18) |
| same 18 splits | `blocksat.py` (CaDiCaL CEGAR) | 18/18 UNSAT (cross-check) |
| all 114 three-block partitions of 37 | `blocksat.py` | **114/114 UNSAT** (each ≤ 10 s) |
| `1^t + (37−t)`, t = 1, 2, 3, 4 (every perturbation on ≤ 4 sites, plus all S₃₇₋ₜ-invariant mixing) | `blocksat.py` | **UNSAT** (4.7 s at t = 4) |
| `1^5 + 32` | `blocksat.py` | TIMEOUT at 900 s |
| guided 4-block (BBR-like, pocket-like) | `blocksat.py`, 600 s cap | see [`d4_n37/sweep_k4_guided_N37.txt`](d4_n37/sweep_k4_guided_N37.txt) and below |

Guided 4-block runs:

| partition | result |
|:--|:--|
| 1+1+2+33 | UNSAT (0.7 s) |
| 1+1+9+26 | UNSAT (7 s) |
| 1+12+12+12 | UNSAT (22 s) |
| 1+9+13+14 | UNSAT (61 s) |
| 1+4+16+16 | UNSAT (76 s) |
| 1+9+9+18 | UNSAT (76 s) |
| 4+4+4+25, 2+9+9+17, 4+9+12+12, 5+8+12+12, 9+9+9+10, 3+10+12+12, 6+9+11+11 | TIMEOUT (600 s) |

Every guided partition with a singleton block closed within 80 s. Every one without a singleton
timed out. None returned SAT.

The `t = 4` row is the direct test of the 48-pocket. The pocket's S is a 4-set, and its outside
sites carry identical labels. Any realisation that treats the 33 outside sites uniformly lies in
the `1⁴ + 33` family, which is UNSAT. A real escape would have to break the outside symmetry in
at least two ways: the pocket's 13 "absorbed" sites sit in cliques, not in one uniform orbit.

## 7. Open, and what would move it

* **Close 48 → 72 or more at d = 4.** This needs a d = 4 replacement for Codex's two global
  steps:
  1. a D = 0 obstruction for `q₀ = e₁+…+e₄`. Block cubes fail, so try F₂-linear (non-block)
     subspaces inside `Z(q₀)` of dimension ≥ 9, or the F₃ rank argument of `parallel_lines28.py`;
  2. a parity / graph argument that removes the (0,1)-run faces at all s, not just even s.
* **Genuine small-budget CEGAR.** A budgeted master at k ∈ [48, 100] needs full `2³⁷` sweeps per
  candidate (Codex's bit-sliced verifier scaled by 512, roughly 1–2 min each). That is feasible
  but was not run here.
* **4-block partitions without a singleton block** all timed out with this encoding.
* **The remaining 4-block partitions** (378 in total; 13 guided ones were run) and `1^5 + 32`
  need more than 10–15 min each with this encoding.

## Reproduce

From `experiments/break_gap/d4_n37/`:

```sh
python3 bounds_d4.py                          # sections 3-5 (stdlib only; < 1 s)
gcc -O3 -o block2 block2.c && for a in $(seq 1 18); do ./block2 37 $a | tail -1; done
pip install python-sat numpy
./sweep.sh 3 37 4 600                         # all 3-block partitions
python3 blocksat.py 4 1 1 1 1 33              # 4 free sites + 33
xargs -P 3 -I{} sh -c 'timeout 600 python3 blocksat.py 4 {}' < guided4.txt
```

## Follow-up: mod-6 interchangeable-core scan

See [`d4_n37/CORE_SCAN.md`](d4_n37/CORE_SCAN.md). This ports Codex's compiled scanner to degree 4.

* At N = 37, every split from 37+0 down to 28+9 is exactly UNSAT. This includes 32+5
  (`1⁵ + 32`), which the scan decides in 1 ms after CaDiCaL timed out at 900 s.
* 27+10 hits the 300 s cap with 4 of 12 roots done. The open roots include the d = 3 BBR pair
  on the 27-site core, extended by 10 specials.
* At d = 3, Codex's open 13+15 case is closed: UNSAT in 194 s with tie-break, 340 s without.

## Follow-up: k = 0 lifts and the q = q₀ b-only problem

See [`d4_n37/K0_AND_QFIXED.md`](d4_n37/K0_AND_QFIXED.md).

* **27+10, k = 0 roots.** S₁₀ is UNSAT for both roots, and S₅×S₅ is UNSAT for root (3,5,1).
  The cyclic and dihedral couplings and the unrestricted lift are undecided at 60 s. No lift
  was found.
* **q = q₀ b-only.** Structured AGL-type searches are inconclusive: mod-3 masters time out
  even on a solvable calibration.
* **Linear F₃ certificate.** It provably does not exist, because `Σ_{j≤8} (−1)^j e_j = [9 | |x|]`
  vanishes on all 17 layers.

## Follow-up: sparse quartic hypergraph b + exact F₂ q-feasibility annealing

See [`d4_n37/hyperq/HYPERQ.md`](d4_n37/hyperq/HYPERQ.md).

* **Engine.** For fixed b, q-feasibility is an exact F₂ system. It is reduced without loss to
  monomial orbits of an odd-order group (C₃₇: 2,014 columns). A bit-sliced subcube Möbius
  scanner checks all 2³⁶ points in 8 s.
* **Calibration.** The engine recovers and exactly verifies the symmetric d = 3, N = 27 pair and
  every d = 4, N = 20..36 pair. The annealer, starting from random sparse b, reaches verified
  non-symmetric witnesses only up to N = 16.
* **N = 37.** Ten 600 s runs. Not broken: no b was even seed-consistent. At the best b, about
  39% of dependent active rows are still inconsistent; random b gives 50%, and a valid pair
  needs 0%.
* **(d+1)-set lemma, exact for every q.** Every 5-set of variables must contain a monomial
  support of b. Typical sparse b at N = 37 violate it on about 80% of 5-sets. Once it is
  enforced, the smallest dual certificates found are about 920–1,000 orbit rows.
