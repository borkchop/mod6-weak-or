# Nonlinear square-form gap: `d_3^sq(q)` vs `o(Z(q))`

* `o(Z)` is the least `deg_{F₃} P` with `P(0) = 1` and `P = 0` on `Z∖{0}`.
* `d_3^sq(q)` is the least `deg_{F₃} b` with `b(0) = 0` and `b ∈ {1,2}` on
  `Z∖{0}`.

Since `b² = 1` on `Z∖{0}`, `P = 1 − b²` gives `o ≤ 2 d_3^sq`, so
`⌈o/2⌉ ≤ d_3^sq`. A **strict gap** means `d_3^sq > ⌈o/2⌉`.

## Method

* **`o(Z)`.** The separator comes from `trace_cubic_gate/origin_f3.cpp` and the
  dual measure of degree `o − 1` from `dual_f3.c`. Both are checked by
  `trace_cubic_gate/verify.py`, which also rejects a tampered dual.
* **`d_3^sq` (`sq_sat.py`).** The value table of `b` is encoded with one-hot F₃
  values per point.
  * `deg b ≤ D` is imposed by one alternating `(D+1)`-cube sum per `|x| > D`.
    The cube is spanned by the lowest `D+1` bits of `x`. These equations are
    triangular in `x`, so they form a basis of the constraints
    `{c_x = 0 : |x| > D}`.
  * The sign symmetry `b → −b` is broken by fixing one value.
  * `run_gap.py` solves at `D = ⌈o/2⌉`. A SAT witness closes the question,
    because the lower bound comes from the certified linear dual. If that
    level is UNSAT, it raises `D`.
* **`verify_sq.py`.** Independent check of each witness: F₃ Möbius degree of
  `b`, `b(0) = 0`, `b ≠ 0` on `Z∖{0}`. A tampered copy (`b(z) := 0`) must be
  rejected.
* **`deg2_dfs.c`.** Independent check of UNSAT at `D = 2`, with no SAT solver:
  exhaustive DFS over the ANF coefficients `a_k`, `a_{ik}`, coordinate by
  coordinate, pruning on `b(x) = 0` for `x ∈ Z`. No symmetry is used.
* **`certify_gap.py`.** Reruns the DFS on every claimed strict gap. It also
  extracts an unsatisfiable core `Z' ⊆ Z∖{0}` (glucose assumption cores) and
  re-confirms `Z'` with the DFS.

Every script calls `signal.alarm(180)`.

## Results (`gap_*.tsv`, `certify_*.out`, `sym_e123.out`)

All witnesses `b` were verified, with the tamper rejected. All `o` values have
a separator and a dual.

| q | N | deg q | `o(Z)` | `d_3^sq` | `2d−o` | strict gap `d − ⌈o/2⌉` | certificate |
|---|---:|---:|---:|---:|---:|---:|---|
| `e1+e2+e3` | 6 | 3 | 1 | 1 | 1 | 0 | witness |
| `e1+e2+e3` | 8 | 3 | 2 | 1 | 0 | 0 | witness |
| `e1+e2+e3` | 10 | 3 | 2 | 1 | 0 | 0 | witness |
| `e1+e2+e3` | 12 | 3 | 3 | 2 | 1 | 0 | witness (non-symmetric; the best symmetric `b` has degree 3) |
| `e1+e2+e3` | 14, 16 | 3 | 3, 4 | ≤ 3 (symmetric) | | ≤ 1 | open (the general SAT search timed out) |
| parity `[|x| odd]` | 6 | 1 | 3 | 2 | 1 | 0 | witness |
| **parity** | **8** | 1 | 4 | **3** | 2 | **1** | UNSAT@2: glucose/cadical and DFS (1.2·10⁸ nodes) |
| parity | 10 | 1 | 5 | 3 | 1 | 0 | witness |
| `e2` | 6, 8 | 2 | 2, 2 | 1, 1 | 0 | 0 | witness |
| `e1+e2` | 6 | 2 | 3 | 2 | 1 | 0 | witness |
| **`e1+e2`** | **8** | 2 | 4 | **3** | 2 | **1** | UNSAT@2: SAT and DFS (7·10⁷ nodes) |
| `e1+…+e4` | 6, 8 | 4 | 2, 4 | 1, 2 | 0 | 0 | witness |
| BBR `[|x|≢0 mod 8]` | 8 | 7 | 1 | 1 | 1 | 0 | witness |
| `Tr(x^7)` | 6 | 3 | 4 | 2 | 0 | 0 | witness |
| **`Tr(x^7)`** | **8** | 3 | 4 | **3** | 2 | **1** | UNSAT@2: SAT and DFS (2·10⁸ nodes) |
| random cubic s0, s1 | 6 | 3 | 3, 3 | 2, 2 | 1 | 0 | witness |
| **random cubic s0, s1** | **8** | 3 | 4, 4 | **3, 3** | 2 | **1** | UNSAT@2: SAT and DFS (4.3·10⁸, 9.0·10⁷ nodes) |
| sparse 4-term cubic | 6, 8 | 3 | 4, 6 | 2, 3 | 0 | 0 | witness |
| random quadratic s0, s1 | 6 | 2 | 3, 4 | 2, 2 | ≤ 1 | 0 | witness |
| **random quadratic s0, s1** | **8** | 2 | 4, 4 | **3, 3** | 2 | **1** | UNSAT@2: SAT and DFS (1.0·10⁸, 4.2·10⁷ nodes) |

**BBR calibration.** None of the BBR-type symmetric controls is ruled out
falsely: every symmetric `q` either matches `⌈o/2⌉` or has a DFS-certified
gap. These are mod 2, mod 4 (`e1+e2+e3`), mod 8, and the degree-2 and degree-4
symmetric functions.

**Symmetric `e1+e2+e3` up to N = 28 (`sym_e123.out`).** The least degree of a
symmetric `b = Σ c_j C(|x|, j)` is:
* 1 for N ≤ 11;
* 3 for N = 12..27;
* 4 for N = 28.

Each was checked on the full cube for N ≤ 16. At N = 12 a non-symmetric
degree-2 `b` exists, so symmetric partners are not optimal.

## Key question: does `d_3^sq` beat `⌈o/2⌉`?

**Yes, strictly, at N = 8.** The gap appears for:
* parity;
* `e1+e2`;
* `Tr(x^7)`;
* both random cubics;
* both random quadratics.

In each case `o = 4` while `d_3^sq = 3`. So no degree-4 origin separator of
`Z∖{0}` is of the form `1 − b²` with `deg b = 2`.

On the linear floor `e1+e2+e3` there is **no** strict gap for N ≤ 12:
`d_3^sq = ⌈o/2⌉`, and at N = 12 this needs a non-symmetric `b`. N = 14 and 16
are open, with `d_3^sq ∈ {2, 3}`.

**Obstruction.** It is global, not local. The unsatisfiable core for
`Tr(x^7)` at N = 8 keeps 125 of the 127 points of `Z∖{0}`, spread over all
weights (listed in `certify_gap.out`). Two further random cubics drawn
separately, not the table's rows, keep 119 of 127 and 129 of 131. Each core was
re-confirmed UNSAT by the DFS. The pattern fits a counting threshold:
* **Linear `P`:** an F₃-linear system of `|Z|` equations in `M_D` unknowns,
  feasible roughly when `M_D ≳ |Z|`.
* **Nonlinear `b`:** `3^{M_D}` candidates, each surviving with probability
  about `(2/3)^{|Z|}`. Feasibility needs `M_D log 3 ≳ |Z| log(3/2)`, that is
  `M_D ≳ 0.37 |Z|`.

At N = 8 with `|Z| ≈ 127`: for `D = 2`, `M_D = 36` and
`36 log 3 < 127 log 1.5`, so it fails; `D = 3` succeeds. In general, for dense
`Z` (`|Z| ≈ 2^{N−1}`), the heuristic puts `d_3^sq` near `N/2 − Θ(√N)`. The
separator degree `o` sits near `N/2` too, so `2 d_3^sq − o` grows like `N/2`.

Structured `Z` with `o ≪ N/2` (`e1+e2+e3`, BBR) escapes this count, and there
`d_3^sq = ⌈o/2⌉` wherever it was decided.

## Not done (20-minute cap)

* General `d_3^sq` for `e1+e2+e3` at N = 14, 16.
* Exact values for every family at N ≥ 10. The SAT runs were cut by the
  180 s alarm.
* Unsatisfiable cores for the table's own random rows (the cores above for
  random cubics come from a separate draw).
* An algebraic invariant explaining the parity gap at N = 8.
