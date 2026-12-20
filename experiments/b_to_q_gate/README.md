# The b → q gate: exact d₂(b) for nonlinear ternary b

Base: `origin/main` at `08f772a`. No Lean files. Every script runs under `alarm(180)`, and
the whole session ran under a 20-minute wall-clock cap. These are computations, not proofs
in Lean.

## Definition

For `b : {0,1}^N → F_3` with `b(0) = 0`, let `S(b) = {x ≠ 0 : b(x) = 0 mod 3}`. Then
`d₂(b)` is the least degree of a multilinear `q` over F₂ with `q(0) = 0` and `q = 1` on all
of `S(b)`, and `d₂(b) = 0` when `S(b)` is empty. Any such pair `(q, b)` has no nonempty
common zero, so it is a weak-OR pair.

**Certificates.** The claim `d₂(b) = d` needs two witnesses, and both are checked by
[`verify.py`](verify.py), which imports none of the search code.

* **Primal.** A `q` with monomials of degree 1..d only, equal to 1 on every point of `S(b)`.
  The verifier recomputes `S(b)` from the coefficients of b.
* **Dual at d−1.** An odd-size `u ⊆ S(b)` such that every monomial `m` with
  `1 ≤ |m| ≤ d−1` lies below an even number of points of `u`. Summing a degree-≤ d−1 `q`
  over `u` gives 0, but `q = 1` on `u` gives `|u| = 1 mod 2`. Equivalently, `u ∪ {0}` is a
  codeword of `RM(d−1, N)^⊥ = RM(N−d, N)`.

**Tamper tests.** Each row flips the lowest-degree monomial of `q`, and separately moves
one point of `u` to another point of `S(b)` (or deletes it when `S(b)` has no other point).
Both tampered copies must be rejected.

## Solver

[`d2solve.c`](d2solve.c) does bitpacked, row-incremental F₂ elimination over the monomials
of degree 1..k, taking the rows of `S(b)` in random order.

* Once the column rank is full, the solution is unique. It is expanded by a Möbius
  transform and checked against all of `S(b)`.
* A violating point, if any, is then eliminated. It must reduce to `0 = 1`. Each row's
  history bitset records which pivot rows were combined, and that history gives `u`.

The wrapper is [`lib.py`](lib.py). The families of b are in [`fam.py`](fam.py), the
benchmark in [`bench.py`](bench.py), the annealing search in [`search.py`](search.py), and
the summaries are built by [`tables.py`](tables.py).

## Calibration: b = Σxᵢ

The solver gives **`d₂ = ⌊N/3⌋` for N = 3..14**, and both witnesses verify at every N. This
is one less than the `⌊N/3⌋ + 1` stated in the task.

At N = 3, `S = {111}` and `q = x₁` already works, so `d₂ ≤ 1` under the definition above.
The `+1` must therefore come from a different convention, such as also forcing `q` on some
other set. The convention could not be traced: the repository on `main` contains no
`⌊N/3⌋+1` statement.

## Verdicts

All numbers below are exact for the specific b shown, with verified primal and dual
witnesses. Minima over a family are minima over the b's that were sampled or searched. They
are not exhaustive over the family, except for the symmetric classes, which are enumerated
completely up to scaling (b and 2b have the same S).

* **Best symmetric degree-2 b: `e₁ − e₂`, with `d₂ = ⌊N/3⌋` for N = 6..15.** The reason is
  that `(e₁ − e₂)(w) = w(3−w)/2` vanishes mod 3 iff `3 | w`, so `S(e₁ − e₂) = S(e₁)`.
  The largest N at which some symmetric degree-2 b has `d₂ ≤ 2` is **N = 8**.
* **Non-symmetric degree-2 b is strictly better than every symmetric degree-2 b at N = 10
  (2 vs 3), N = 12 (3 vs 4) and N = 13 (3 vs 4).**
  * All three witnesses passed `verify.py` inside the run and a separate pure-Python brute-force
    recheck ([`recheck.py`](recheck.py), output in `results/recheck.txt`): 0 nonzero
    common zeros of `(q, b)` over all `2^N` inputs, and the dual holds at `d−1`.
  * The mechanism is padding. `S(b)` avoids two coordinates entirely, and on the other N−2
    coordinates it equals `S(e₁)`, so `d₂ = ⌊(N−2)/3⌋`.
  * The N = 10 witness is `e₁ − e₂` on 10 variables with three coefficients changed: the
    linear terms of x₃ and x₆ become 2, and x₃x₆ becomes 1. The primal is `q = e₂` on the
    other 8 variables, and the dual `u` has 5 points: four of weight 3 and one of weight 6.
  * Purely additive padding `b = (e₁−e₂)(y) + g(z)` cannot go beyond 2 extra bits.
    `e₁ − e₂` takes only the values {0, 1}, so g would have to equal 1 on every nonzero z
    with `g(0) = 0`. That function is the OR of z, which needs degree `|z|` over F₃.
* **`d₂ ≤ 2` at N ≥ 11 for degree-2 b: not found.** The best found was 3 at N = 11 (two
  searches) and 3 at N = 12. This is UNKNOWN, not a proof that it cannot be done.
* **Adversarial minimum `min_{deg b ≤ 2} d₂(b)` found:** N = 10: 2, N = 11: 3, N = 12: 3,
  N = 13: 3, N = 14: 4, N = 16: 5. These are upper bounds, from short annealing runs: 101 iterations
  at N = 16 and fewer than 10⁴ at N = 14. At N = 10..14 they match `⌊(N−2)/3⌋`. N = 16
  is inconclusive.
* **Degree-3 b is much stronger.** The symmetric `b = e₁ + e₃` has `d₂ = 1` for
  N = 6..13: there `S` contains only odd weights, so `q = e₁` works. Symmetric degree-3 b
  reach `d₂ ≤ 2` through N = 16 (`b = e₂ + 2e₃`).
* **Random, sparse, low-rank and block-sum b are far worse** than the structured ones: see
  the family table.

### What the dual obstructions look like

* **For `e₁ − e₂`**, `u` lies entirely on weights ≡ 0 (mod 3) and always contains the
  all-ones point when `3 | N`. At N = 9 the weight histogram is {3: 9, 6: 9, 9: 1}; at
  N = 12 it is {3: 24, 6: 102, 9: 24, 12: 1}.
* **For the padded witnesses**, `u` lives inside the padded copy of `S(e₁)` and never
  touches the two separated coordinates. At N = 10 that is {3: 4, 6: 1}.
* **For random b**, `u` spreads over all weights with a roughly binomial profile and is
  large: 411 points at N = 12.

## Tables

Generated by `python3 tables.py` from `results/bench.jsonl` and `results/search.jsonl`. The benchmark ran 3 random samples per N for the degree-2 families (rand, sparse, low-rank, block-sum), 2 for rand3, and 1 for the other degree-3 families. Every row is verified, and both tamper tests reject. A "-" means the row was not reached within the call's `alarm(180)`, which ended the symmetric degree-2 job before (1,1) and (1,2) at N = 16 and the low-rank degree-2 job at N = 16.

rows=285  all primal ok=True  all dual ok=True  tampered q rejected=284/284  tampered u rejected=269/269

| family | N=6 | N=7 | N=8 | N=9 | N=10 | N=11 | N=12 | N=13 | N=14 | N=15 | N=16 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| sym2:a=(0, 1) | 4 | 5 | 5 | 5 | 6 | 6 | 6 | 7 | 7 | 7 | 8 |
| sym2:a=(1, 1) | 3 | 3 | 4 | 5 | 6 | 7 | 8 | 8 | 9 | 10 | - |
| sym2:a=(1, 2) | 2 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 4 | 5 | - |
| sym3:a=(0, 0, 1) | 2 | 2 | 2 | 2 | 2 | 3 | 3 | 3 | 3 | 3 | 3 |
| sym3:a=(0, 1, 1) | 1 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 9 |
| sym3:a=(0, 1, 2) | 1 | 1 | 1 | 1 | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| sym3:a=(1, 0, 1) | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 3 | 4 |
| sym3:a=(1, 0, 2) | 3 | 4 | 5 | 6 | 7 | 8 | 8 | 8 | 8 | 8 | 8 |
| sym3:a=(1, 1, 1) | 2 | 2 | 2 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 4 |
| sym3:a=(1, 1, 2) | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 5 | 5 | 5 | 5 |
| sym3:a=(1, 2, 1) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 8 | 9 |
| sym3:a=(1, 2, 2) | 3 | 4 | 4 | 5 | 5 | 5 | 5 | 5 | 5 | 5 | 5 |
| block2 | 3 | 4 | 3 | 4 | 5 | 5 | 6 | 6 | 7 | - | - |
| block3 | 3 | 3 | 3 | 4 | 5 | 6 | 6 | 7 | 6 | - | - |
| lowrank2 | 3..4 | 3..4 | 4 | 4..5 | 5 | 5..6 | 6..7 | 6..7 | 7 | 7..8 | 8 |
| lowrank3 | 3 | 4 | 4 | 5 | 6 | 6 | 7 | 7 | 7 | - | - |
| rand2 | 2 | 3 | 3..4 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 |
| rand3 | 3 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 |
| sparse2 | 3..4 | 3..6 | 4..7 | 5..7 | 5..6 | 7 | 7..8 | 8..10 | 8..10 | 8..11 | 10..11 |
| sparse3 | 3 | 3 | 4 | 5 | 5 | 5 | 7 | 6 | 6 | - | - |

Caveat: the N=16 entry in the next line compares only the classes that finished. (1,2) was not reached at N = 16, and it equals ⌊16/3⌋ = 5 there, because S(e₁ − e₂) = S(e₁) and d₂(e₁) = ⌊N/3⌋ was verified only through N = 14 in this run.

best symmetric degree-2: N=6: 2 ((1, 2)), N=7: 2 ((1, 2)), N=8: 2 ((1, 2)), N=9: 3 ((1, 2)), N=10: 3 ((1, 2)), N=11: 3 ((1, 2)), N=12: 4 ((1, 2)), N=13: 4 ((1, 2)), N=14: 4 ((1, 2)), N=15: 5 ((1, 2)), N=16: 8 ((0, 1))
  max N with some symmetric degree-2 b having d_2 <= 2: 8
best symmetric degree-3: N=6: 0 ((1, 2, 1)), N=7: 1 ((0, 1, 1)), N=8: 1 ((0, 1, 2)), N=9: 1 ((0, 1, 2)), N=10: 1 ((1, 0, 1)), N=11: 1 ((1, 0, 1)), N=12: 1 ((1, 0, 1)), N=13: 1 ((1, 0, 1)), N=14: 2 ((0, 1, 2)), N=15: 2 ((0, 1, 2)), N=16: 2 ((0, 1, 2))
  max N with some symmetric degree-3 b having d_2 <= 2: 16

| N | deg b | start | seed | iters | best d_2 | abs S | verified (primal, dual) | abs u | u weight histogram |
|---|---|---|---|---|---|---|---|---|---|
| 10 | 2 | sym:1,2 | 1 | 626054 | 2 | 84 | True, True | 5 | {'3': 4, '6': 1} |
| 10 | 2 | rand | 3 | 232889 | 4 | 189 | True, True | 15 | {'1': 1, '3': 2, '4': 3, '5': 2, '6': 2, '7': 2, '8': 2, '9': 1} |
| 11 | 2 | sym:1,2 | 5 | 217934 | 3 | 169 | True, True | 21 | {'3': 7, '6': 7, '9': 7} |
| 11 | 2 | json:10 | 9 | 201581 | 3 | 169 | True, True | 19 | {'3': 9, '6': 9, '9': 1} |
| 12 | 2 | sym:1,2 | 1 | 132615 | 3 | 340 | True, True | 35 | {'3': 15, '6': 19, '9': 1} |
| 12 | 2 | rand | 2 | 12493 | 5 | 1193 | True, True | 411 | {'1': 1, '2': 5, '3': 25, '4': 50, '5': 82, '6': 98, '7': 74, '8': 47, '9': 19, '10': 9, '11': 1} |
| 12 | 2 | sym:1,2 | 5 | 126429 | 3 | 340 | True, True | 35 | {'3': 15, '6': 19, '9': 1} |
| 12 | 2 | json:10 | 9 | 119887 | 3 | 340 | True, True | 35 | {'3': 15, '6': 19, '9': 1} |
| 13 | 2 | json:10 | 3 | 88617 | 3 | 682 | True, True | 33 | {'3': 7, '6': 19, '9': 7} |
| 14 | 2 | sym:1,2 | 1 | 9679 | 4 | 2389 | True, True | 199 | {'3': 15, '4': 1, '5': 2, '6': 92, '7': 23, '8': 19, '9': 31, '10': 10, '11': 4, '12': 1, '13': 1} |
| 14 | 2 | rand | 2 | 539 | 6 | 5263 | True, True | 1733 | {'1': 1, '2': 10, '3': 34, '4': 117, '5': 223, '6': 319, '7': 359, '8': 296, '9': 218, '10': 95, '11': 51, '12': 10} |
| 16 | 2 | sym:1,2 | 1 | 101 | 5 | 18781 | True, True | 1205 | {'2': 1, '3': 30, '4': 14, '5': 35, '6': 327, '7': 103, '8': 120, '9': 365, '10': 88, '11': 63, '12': 43, '13': 12, '14': 2, '15': 2} |
| 12 | 3 | rand | 2 | 8440 | 5 | 1139 | True, True | 389 | {'1': 1, '2': 12, '3': 18, '4': 46, '5': 82, '6': 100, '7': 70, '8': 37, '9': 17, '10': 4, '11': 2} |
| 14 | 3 | rand | 2 | 735 | 6 | 5213 | True, True | 1737 | {'1': 2, '2': 6, '3': 28, '4': 121, '5': 207, '6': 313, '7': 377, '8': 306, '9': 225, '10': 115, '11': 29, '12': 6, '13': 2} |
| 14 | 3 | sym:0,1,2 | 3 | 64149 | 2 | 5020 | True, True | 9 | {'5': 4, '9': 4, '10': 1} |
| 16 | 3 | sym:1,2,1 | 1 | 10 | 7 | 21166 | True, True | 7431 | {'3': 4, '4': 35, '5': 136, '6': 401, '7': 2010, '8': 1759, '9': 1360, '10': 934, '11': 486, '12': 215, '13': 72, '14': 15, '15': 4} |
| 16 | 3 | rand | 2 | 14 | 7 | 21584 | True, True | 7401 | {'1': 2, '2': 12, '3': 71, '4': 194, '5': 466, '6': 919, '7': 1331, '8': 1396, '9': 1295, '10': 915, '11': 516, '12': 209, '13': 63, '14': 12} |

Dual obstructions u for the best symmetric degree-2 b = e1 - e2 (weight histogram of u, at k = d_2 - 1):
  N=6: d_2=2, |S|=21, |u|=3, weights={'3': 2, '6': 1}
  N=7: d_2=2, |S|=42, |u|=5, weights={'3': 4, '6': 1}
  N=8: d_2=2, |S|=84, |u|=5, weights={'3': 4, '6': 1}
  N=9: d_2=3, |S|=169, |u|=19, weights={'3': 9, '6': 9, '9': 1}
  N=10: d_2=3, |S|=340, |u|=27, weights={'3': 13, '6': 13, '9': 1}
  N=11: d_2=3, |S|=682, |u|=33, weights={'3': 7, '6': 19, '9': 7}
  N=12: d_2=4, |S|=1365, |u|=151, weights={'3': 24, '6': 102, '9': 24, '12': 1}
  N=13: d_2=4, |S|=2730, |u|=179, weights={'3': 16, '6': 118, '9': 44, '12': 1}
  N=14: d_2=4, |S|=5460, |u|=237, weights={'3': 16, '6': 122, '9': 96, '12': 3}
  N=15: d_2=5, |S|=10921, |u|=971, weights={'3': 37, '6': 418, '9': 474, '12': 41, '15': 1}

## Reproduce

```sh
gcc -O3 -march=native -shared -fPIC -o libd2.so d2solve.c
python3 bench.py sym2 6 16 0 0 results/bench.jsonl      # family NMIN NMAX COUNT SEED OUT
python3 search.py 10 2 100 1 sym:1,2 results/search.jsonl  # N DEG SECONDS SEED START OUT
python3 recheck.py && python3 tables.py
```

The run log is in `results/rc.txt`. `rc=142` means the call was stopped by `alarm(180)` and its partial rows were kept. The last queued search, degree 3 at N = 12 from `sym:1,2,1`, was stopped at the 20-minute budget.

