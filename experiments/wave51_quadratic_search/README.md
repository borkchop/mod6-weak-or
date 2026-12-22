# Wave 51: adversarial search for quadratics beating `M(d, 2) ≥ 3d + 4`

**Question.** We know `3d + 4 ≤ M(d, 2) ≤ d² + 6d + 4`. Is `M(d, 2)` linear? Concretely, does any quadratic `F` over
`F₃` (with `F(0) = 0`) beat the two-squares benchmark? That means `o₂(Z(F)) ≤ 2` at `N = 11, 12`, `≤ 3` at `N = 14`,
or `≤ 4` at `N = 17, 18`.

**Verdict: nothing beats `3d + 4`.** The open cells `M(2,2) ≥ 11` and `M(3,2) ≥ 14` remain undecided; everything found
is consistent with `M(d, 2) = 3d + 4`.

* **Annealing** reaches the known `N = 10` optimum but stalls at `N = 11` (best 23 escapes). At `d = 3` it cannot even
  reproduce the known `N = 13` witness, so it says nothing either way there.
* **Structured families** (incidence squares, Paley, Reed–Muller, graph forms) never even reach the benchmark.
* **Exact SAT results:**
  - For 15 structured degree-2 `g` at `N = 11` (the inverted `g → F` problem), no quadratic `F` exists.
  - Four distinct `N = 10` `g`'s, from both known extremal types, do not extend to `N = 11`.
* **Structure finding.** There are at least two extremal types at `N = 10`. The second is a single mod-6 integer
  quadratic built on a graph (see §3).

## 1. Searches

An *escape* is a point `x ≠ 0` with `F(x) = 0` and `g(x) = 1`. A pair is valid exactly when it has 0 escapes.

| tool | what it anneals | control | target result |
|---|---|---|---|
| `sa2.c` | `(F, g)` jointly; objective = escapes | `N=7, k=1` found; `N=10, k=2` missed (56) | `N=11`: 201 |
| `saisd.c` | `F` only; best `g` found by Prange information-set decoding over degree-`≤ k` monomials on `Z∖{0}` (exact at 0) | `N=10, k=2` found in 1 of 4 runs of 280 s; `N=13, k=3` missed (≈ 960–1000) | `N=11`: 7 runs, 80 CPU-min, best **23** |
| `p6sa.c` | one integer quadratic mod 6, full or graph-shaped | `N=10`: best 43 / 21 | `N=11`: best 202 / 54 |
| `sa2 … fixed:g` | `F` with `g` frozen | own-`g` control missed (35) | `N=11`: 198–247 |

Logs: `data/ctl10_*`, `data/n11_*`, `data/n11b_*`, `data/n13_*`, `data/p6_*`, `data/inverted.txt`.

## 2. Structured families (`structured.py`, [data](data/structured.jsonl))

Each family is scored by exact `o₂`, capped at the benchmark `⌈(N−4)/3⌉`, with 40 random sign and weight choices per
structure.

* **Overlapping squares** `Σ_B ε_B (Σ_{i∈B} x_i)² + L` over:
  - grids 3×4, 4×4, 3×5, 3×6 (rows plus columns);
  - lines of the Fano plane, PG(2,3) and AG(2,3);
  - stars of K₅ and K₆;
  - F₂⁴ affine hyperplanes and 2-flats (Reed–Muller).
* **Graph forms** `Σ wᵢxᵢ + c Σ_E xᵢxⱼ` on:
  - Paley(5, 9, 13, 17), Petersen, L(K₅) and Clebsch;
  - the cycles C₁₁, C₁₂, C₁₄ and the circulants C₁₂(1,3), C₁₄(1,3).

Every structure is **above** the benchmark, except Paley(5), which equals it. None beats it.

## 3. Exact SAT (`ext.py`, `ext2.py`, on Wave 48's `cell_sat.build`)

**Inverted `g → F`.** "`F ≠ 0` on `{g = 1}∖{0}`" is not a linear condition over `F₃`. With `g` fixed it is an exact SAT
instance ([log](data/fixg_exact.jsonl)):

* The control (the `N = 10` witness's own `g`) is SAT in 0.08 s.
* All 15 structured `N = 11` `g`'s in `gfix/` are **UNSAT**, in 0.2–32 s each. They are `e₁+e₂`, `e₂`, `e₁`+matching,
  `e₁`+cycle, 8 random graphs, and 3 extensions of the `N = 10` witness `g`.

**Extension.** Any `N = 11` pair, restricted to `x₁₀ = 0`, is an `N = 10` pair. So fix `g` on monomials avoiding `x₁₀`
and leave `F` and all `x₁₀`-monomials of `g` free. UNSAT means that `N = 10` `g` is a dead end
([log](data/sat_extension.jsonl)):

| `N = 10` base `g` | extends to `N = 11`? |
|---|---|
| annealer witness (`g_w10.txt`) | UNSAT, 5.7 s |
| squares family, `g` derived by SAT (`g_sq10.txt`, `gsq10.py`) | UNSAT, 7.2 s |
| Wave 48 `sat_10_2_2.json` | UNSAT, 2.5 s |
| Wave 48 `squares_d2.json` | UNSAT, 18.1 s |
| Wave 48 `squares_d3.json` (`N = 13 → 14`, `d = 3`) | no answer in 3000 s ([log](data/sat_extension_N13_to_N14.jsonl)) |

Sampling many more `N = 10` `g`'s with unconstrained SAT (`ext.py gen10`) returned none in 6 minutes
([log](data/gen10_attempt.jsonl)).

**Two extremal types at `N = 10`.** `saisd` independently found `witnesses/anneal_N10_k2.txt`, with `|Z| = 335` and
Boolean rank 6. That matches the invariants of Wave 48's SAT witness. The squares family has `|Z| = 85` and rank 2.

Both rank-6 witnesses have the same shape: `g`'s quadratic monomials are exactly `F`'s quadratic support. So the pair is
one integer quadratic

`P(x) = Σ wᵢxᵢ ± Σ_{ij ∈ E} xᵢxⱼ (mod 6)`

on a graph `E`, with no nonzero root mod 6. The annealer's graph has 12 edges; Wave 48's has 14.

## 4. What would decide it

* **`d = 2`:** enumerate the `g`'s of all `N = 10` pairs up to variable permutation (or run the full `N = 11` cell SAT
  for longer than Wave 48's hour). Then run the 3–18 s extension test on each.
* **`d = 3`:** the `N = 13 → 14` extension of the squares `g` is a single SAT instance that needs more than 50 minutes.

## Verification

`scripts/verify_quadratic_search.py` shares no code with this directory or with Wave 48's encoder. Both modes print
`VERIFIED` and `TAMPER_REJECTED`.

* **`witness`** ([log](data/verify_witness.json) for the in-directory check):
  - Brute-force validity of both rank-6 `N = 10` pairs, the "`g`-quadratic = `F`-support" shape, and no nonzero
    mod-6 root of the CRT polynomial.
  - Tampers: a bumped `F` coefficient, and a dropped `g` monomial.
* **`sat`** ([log](data/verify_sat.log)):
  - Re-decides all 20 SAT claims with a separately written CNF (prefix sums over the lowest bit, `g` evaluated outside
    the solver) and a different solver (Glucose 4); 6 minutes.
  - Tamper: the control becomes UNSAT when one forbidden point is forced to be a zero of `F`.

## Reproduce

```sh
gcc -O3 -march=native -shared -fPIC -o o2lib.so o2lib.c
gcc -O3 -march=native -shared -fPIC -o brank.so brank.c
gcc -O3 -march=native -o saisd saisd.c -lm      # likewise sa2.c, p6sa.c
./saisd 10 2 2 280 8                            # control (seed 2 hits); ./saisd 11 2 <seed> 1200 6 for the target
python3 structured.py 40
python3 ggen.py && python3 ext.py fixg 11 gfix/e1+e2.txt
python3 ext.py ext g_w10.txt
python3 ext2.py ../wave48_interior/witnesses/sat_10_2_2.json
python3 verify_pair.py witnesses/anneal_N10_k2.txt
python3 ../../scripts/verify_quadratic_search.py witness
python3 ../../scripts/verify_quadratic_search.py sat
```
