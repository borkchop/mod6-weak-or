# Vector composition at d = 7: no witness at N ≥ 78

**No N ≥ 78 witness was found.**

* **Settled by the counting lemma, no solver:** the configurations named in the target
  cannot reach 78. These are 8 × 10, every 78-site split into 8 blocks of 9–10 sites,
  and 10 × 8, with a = b = 2 binary and ternary coordinates of degree ≤ 2. The same holds
  for all-quadratic gadgets with a ≤ 3 or b ≤ 2 on blocks of 8–10 sites. The proofs are in
  [LEMMA.md](LEMMA.md).
* **Undecided:** the one class the lemma leaves open at N ≥ 78 with small coordinate
  counts, 8 × 10 with one linear and some quadratic coordinates on each side
  (a ≤ 4, b ≥ 3, r = 4). Exact joint CEGAR runs there ended UNKNOWN.

These are computations outside Lean. The base is `origin/main` at `d6153f6` (PR #33).

**Labels.** "Unrestricted within VC" means that every gadget of the stated shape and every
outer pair (Q, B) is covered, with no symmetry imposed. "Restricted" marks symmetric,
block-invariant or fixed-gadget subclasses. The digit-gadget calibration is
block-symmetric, and its UNSAT results are symmetry-restricted. That is the
characteristic-3 averaging caveat of PR #32.

## 0. Repo check

`lake build` at `4cd0f08` (after PR #29) finished with 18,819 jobs and exit 0. There
were only linter warnings, such as an unused simp argument at
`OriginSeparator.lean:102`. All **876** axiom checks in `Axioms.lean` report exactly
`[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`.

## 1. Class and engine

The class VC(d, r) is defined in [LEMMA.md](LEMMA.md). Blocks carry gadgets
u_i ∈ F_2[x]^a and v_i ∈ F_3[x]^b with coordinate degree tags 1 or 2. The composed
pair is q = Q(u) and b = B(v). The outer degree is at most r and the composed degree
at most d, so q(0) = b(0) = 0.

[`vc.py`](vc.py) runs one exact joint CEGAR. Its SAT variables are the gadget
coefficients, a membership literal in_i(γ) for each block and image γ, and the outer
coefficients of Q and B. For every nonzero input y, the image g_i(y) is computed
through a subset recurrence and forced to be marked. Each counterexample tuple t adds
the clause

    OR_{t_i ≠ 0} ¬in_i(t_i)  ∨  Q(t) = 1  ∨  B(t) ≠ 0.

So master UNSAT on any subset of tuples refutes the whole class. The oracle is a SAT
search over the image product space, or brute force when that space is small. Fixed
blocks, such as symmetric digit gadgets or explicit gadgets from
[`find_gadget.py`](find_gadget.py), use constant membership. The flag `tau_one` adds the
constraints that Lemma 3 implies in the tight case.

**Validation.** [`validate_vc.py`](validate_vc.py) compares the engine with exhaustive
enumeration over every gadget and every outer pair on 24 tiny classes. All 24 agree,
including 6 UNSAT classes. Every SAT witness was brute-force checked on all inputs.
Output is in `results/validate_vc.txt`.

**Verifiers.** Neither verifier imports search code.

* [`verify_orbit.py`](verify_orbit.py) handles block-orbit pairs. It checks
  1 ≤ Σk ≤ d and the coefficient ranges, then evaluates every weight vector, which
  covers all 2^N inputs.
* [`verify_explicit.py`](verify_explicit.py) handles explicit composed polynomials. It
  checks degrees and zero constants, re-expands Q∘u and B∘v independently and compares,
  then checks for common zeros. For N ≤ 22 it tests all 2^N inputs. For larger N it
  tests one representative input per image class, for every class tuple.

## 2. Calibration

**Digit gadgets.** These are symmetry-restricted: block-symmetric. Lucas' theorem makes
block-symmetric degree-d pairs exactly the VC pairs with the digit coordinates
e_{2^j} mod 2 and e_{3^j} mod 3 ([`digits.py`](digits.py)). The engine reproduces every
known block result.

| d | profile | N | result | known |
|---|---|---|---|---|
| 6 | (62) | 62 | SAT, verified | SAT |
| 6 | (63) | 63 | UNSAT | UNSAT |
| 6 | (4,62) | 66 | SAT, verified | SAT |
| 6 | (4,63) | 67 | UNSAT | UNSAT |
| 7 | (71) | 71 | SAT, verified | SAT |
| 7 | (72) | 72 | UNSAT: weight 72 has the origin image | UNSAT |
| 7 | (6,71) | 77 | SAT; `verify_orbit` 0 violations over 503 classes | SAT |
| 7 | (7,71) | 78 | **UNSAT**: CryptoMiniSat, native XOR, 4,395 s, no proof file (prior DRAT in `claude/d7-k4to7-blocks`) | UNSAT |

* The Lean-backed d = 7, N = 77 record (`n77.pair` from `codex/d7-n72-nonlinear-cegar`)
  passes `verify_orbit.py` with 0 violations over 503 weight classes. A copy with one
  coefficient changed is rejected with 71 violations.
* A stale N = 72 witness from a buggy first run is also rejected, at w = 72.
* CaDiCaL and Kissat on the same (7,71) CNF did not finish within 1.5 h and 40 min
  respectively.

**Free gadgets at d = 4 and d = 3.** These runs are unrestricted within VC.

* Lemma 2–4 give a cap of exactly **36 = 2·10 + 2·8** at d = 4, r = 2, a = b = 2, for
  blocks of 5–10 sites. This equals the known d = 4 maximum.
* (10,10,8,8) is tight: |A| = r and |C| = 2r. The joint run ended UNKNOWN after 1,936 s
  with 552 tuple clauses. The τ = 1 variant was stopped before round 25.
* (8,8,6,6) at N = 28 is also tight (|C| = 4 = 2r) and ended UNKNOWN after 959 s.
* The single-block gadget conditions are satisfiable. An 8-bit block with Z(v) = {0}
  and τ = 1 exists (SAT, 191 s). For a = (linear, quadratic), the τ = 1 block exists
  for every n ≤ 10.
* Non-tight composites with three blocks are below. They are unrestricted within VC.

| profile | N | result |
|---|---|---|
| (8,8,6) | 22 | UNKNOWN: 75+ rounds (600 tuple clauses); one master solve overran the 900 s cap and the run was killed at 1,800 s |
| (10,10,6) | 26 | UNKNOWN after 1,070 s (368 tuple clauses) |
| (10,10,8) | 28 | running at push time |

The free-gadget joint search is the bottleneck. Each tuple clause can be dodged by changing
the gadget's image set, and each master solve must also find extremal inner gadgets.

The d = 3 cases were not run, so none of the e₁+e₂+e₃ or e₂+e₃ families covered by
`E123N28.lean` was retested.

## 3. Counting lemma

[LEMMA.md](LEMMA.md) proves four counting statements. With A the blocks where
Z(v_i) ≠ {0} and C those where Z(u_i) ≠ {0}, they are |A| ≤ r, |C| ≤ 2r, the τ/σ
refinements, and the self-separation caps n ≤ 2·Σ(ternary tags) and
n ≤ Σ(binary tags). Pick y_i in each block and restrict to the cube
{z_i·y_i}. Then q, respectively b, must equal OR there, while every outer monomial
restricts to a product of the z_i over the blocks it touches.

[`weak_or_f3.py`](weak_or_f3.py) shows |C| ≤ 2r is sharp for one cube. It finds a
ternary polynomial of degree r that is nonzero exactly off the origin on 2r bits, for
r ≤ 4. [`lemma_table.py`](lemma_table.py) produces `results/lemma_table.json`. The d = 7
summary:

* **All tags 2**, so composed degree ≤ 6. A monomial touches at most 3 blocks. The cap
  is **≤ 60** for blocks of 8–10 with a ≤ 3, and 54 for a = b = 2. Doubly
  self-separating blocks (a ≥ 4) are not bounded by the lemma.
* **One linear coordinate per side, r = 4.** The cap is **40** for b ≤ 2 and **80** for
  b ≥ 3 with a ≤ 4. At 80, every Lemma 3 refinement must be tight on 8 blocks of 10.
* **r = 3:** the cap is ≤ 60 except at a = 5 with b ≥ 3.

So with a = b = 2, the configurations 8 × 10, 78 = (10⁶, 9²) and 10 × 8 are impossible
for any outer degree ≤ 4. That is an unrestricted-within-VC exclusion, with no solver.

## 4. d = 7, N ≥ 78: the surviving class

The class is 8 × 10, u = (linear, quadratic), v = (linear, quadratic, quadratic),
r = 4, d = 7. That gives 2,446 Q-monomials and 16,254 B-monomials.

* **Joint CEGAR:** UNKNOWN. The free run reached 50 rounds (400 tuple clauses) in
  2,584 s and found no model. The run with the implied τ = 1 constraints was stopped
  after about 83 min, before round 25.
* **Necessary block test:** UNKNOWN after 3,000 s of CaDiCaL. Since |A| ≤ 4, at least 4
  blocks need Z(v) = {0}, and all 8 need τ = 1. UNSAT here would refute the class
  outright. Z(v) = {0} alone is SAT in 8 s.

No witness at N ≥ 78 is claimed.

## 5. Positive-witness hunt (in progress)

[`hunt.py`](hunt.py) is a CEGAR over the outer polynomials only, with the gadgets held
fixed. The master is CryptoMiniSat with native XOR for Q(t), and no proof files are
written. The oracle searches the image product space exhaustively when it has at most
3 × 10⁶ tuples, and by SAT otherwise. Any SAT result is a genuine pair, whatever the
gadget restriction. Calibration: with trimmed digit coordinates it reproduces (62), (63),
(4,62) and (4,63) at d = 6, and (71) and (6,71) at d = 7. The (6,71) witness, found again
in 1.3 s, passes `verify_orbit.py` (0 violations over 503 classes). A copy with one
coefficient changed fails with 40 violations.

* A random 6-site vector gadget (u = (linear, quadratic), v = (linear, quadratic)) next to
  a 62-site digit core gives **UNSAT** at N = 68. This is gadget-restricted, and it is
  worse than the symmetric (4,62) at N = 66 for d = 6.
* **d = 7, N = 78 sweep.** A symmetric core plus 5–17 tiny blocks. Digit gadgets on
  blocks of at most 2 sites are degree-≤ 2 vector gadgets: e₁, e₂ mod 2 and e₁ mod 3.
  These runs are symmetry-restricted (block-symmetric). They cover profiles that the
  exact 2- and 3-block maximum of 77 does not. The profiles are (62, 2⁸), (60, 3⁶),
  (62, 4⁴), (54, 3⁸), (56, 2¹¹), (60, 6³) and (62, 1¹⁶). Status at push time: no
  witness yet. See `results/hunt.jsonl` and `results/log_h78_*.txt`.

## Reproduce

Python 3 with `python-sat` and `pycryptosat`. Set `CADICAL` and `DRAT_TRIM` for
`certify.py`.

```sh
python3 validate_vc.py
python3 weak_or_f3.py
python3 lemma_table.py
python3 calib_digits.py
python3 cms_digits.py 7 71
python3 digits_to_orbit.py witnesses/digits_*[0-9].json
python3 verify_orbit.py witnesses/*.orbit.json
python3 verify_explicit.py witnesses/*.json
python3 sweep.py d4_8_8_6 4 2 900 8:22:22 8:22:22 6:22:22
python3 gadget_exist.py 8 22 22 vzero tau1
python3 tau1.py 12 6 7 8 9 10
```

`results/*.jsonl` and `results/*.txt` hold the logs. Generated CNFs and proofs go to
the ignored `out/` directory.
