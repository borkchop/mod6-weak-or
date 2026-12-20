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

RESULTS_PLACEHOLDER
