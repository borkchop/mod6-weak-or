# d = 4, N = 37: k = 0 lifts at 27+10, and the q = q₀ b-only problem

Status: exact runs and bounded heuristics, outside Lean. **Neither attack broke N = 37, and
neither produced a kill certificate.** One clean negative result came out of attack 2: the
natural linear F₃ certificate provably does not exist.

Every run here had a hard wall cap (external `timeout`) of 60–150 s.

## Attack 1: lifting the two wide k = 0 roots at 27+10

The two roots are `(B,H,G) = (3,1,5)` and `(3,5,1)` with `k = 0`. Mod 2 the core part is
`e₁+e₂+e₃`, so this is the d = 3 symmetric pair on the 27-site core.

[`k0lift.py`](k0lift.py) fixes the root and lets all 625 mixed coefficients
(`T ⊆ specials`, `1 ≤ |T|`, `|T| + j ≤ 4`) vary. Optionally, coefficients are tied along the
orbits of a group Γ acting on the 10 specials. It runs CEGAR (`lincegar.py`, CaDiCaL), and every
model is checked exactly on all 1024 × 28 points (y, w).

**Calibration.**
* N = 36, 34+2, root (3,1,1), k = 1: finds a pair, and `verify_core.py` says VERIFIED.
* N = 37, 33+4: UNSAT, which agrees with the earlier SAT and scanner verdicts.
* An earlier draft of `lincegar.py` silently dropped q-side literals. The calibration caught
  this and it is fixed. An uncapped 27+9 trial ran for more than 10 minutes; it was the
  "> 10 min" item, and it has been killed.

**Results (60 s cap per case, `core_runs/k0lift_27p10.txt`).**

| Γ on the 10 specials | root (3,1,5) | root (3,5,1) |
|:--|:--|:--|
| S₁₀ (one 10-block) | UNSAT, 0.05 s | UNSAT, 0.03 s |
| S₅ × S₅ (5+5) | TIMEOUT | UNSAT, 35.4 s |
| S₆ × S₄ (6+4) | TIMEOUT | TIMEOUT |
| C₁₀ | TIMEOUT | TIMEOUT |
| D₁₀ (decagon) | TIMEOUT | TIMEOUT |
| C₅ on two pentagons | TIMEOUT | TIMEOUT |
| D₅ on two pentagons | TIMEOUT | TIMEOUT |
| trivial (direct CEGAR) | TIMEOUT | TIMEOUT |

The 10-block, 5+5 and 6+4 couplings are already settled exactly for **every** root by the
earlier block sweeps: `27+10` in the exhaustive 2-block run, and `27+5+5`, `27+6+4` among the
114 three-block partitions. The cyclic and dihedral couplings and the unrestricted lift are
undecided at 60 s.

**No lift of the d = 3 pair to d = 4, N = 37 was found.**

## Attack 2: q = q₀ fixed, b-only over F₃

The setting:
* `Z = {x : |x| ∈ {5–8, 13–16, 21–24, 29–32, 37}}` (17 layers).
* Need deg b ≤ 4, b(0) = 0, and b ≠ 0 on Z.
* The block-cube kill does not apply: it needs 9 blocks of size ≥ 5.

### Already excluded exactly, by earlier runs

All earlier joint (q, b) searches allowed q = q₀, so they cover this subproblem too:
* every 2-block and 3-block symmetric b;
* every b invariant under S₃₇₋ₜ for t ≤ 4;
* every b whose deviation from a core-symmetric polynomial lives on ≤ 9 sites. This includes
  every perturbation of `b₀ = e₂+e₃+e₄` supported on ≤ 9 variables, via the core scan,
  28+9 and up.

### New structured families: b invariant under {x ↦ a·x + t on Z₃₇ : a ∈ H}

This is [`qfixed.py`](qfixed.py), with a compiled oracle ([`beval.c`](beval.c)) that evaluates
any candidate on millions of random layer points plus `1³⁷`. For H = F₃₇^× (AGL(1,37)) there
are K = 64 orbit unknowns, matching the earlier AGL census.

| master | case | result |
|:--|:--|:--|
| CaDiCaL (one-hot mod-3 chains) | AGL, N = 37, 340 initial rows | TIMEOUT 60 s on the **first** solve |
| CP-SAT (`Σ M c = 3z + t`, t ∈ {1, 2}) | AGL, drop layer 37 (b₀ is a known solution) | TIMEOUT 120 s |
| min-conflicts local search ([`qfixed_ls.py`](qfixed_ls.py)) | AGL, drop 37, random starts | best 1,496 zeros out of 5,000 samples in 60 s |
| same, restarts from b₀ plus 3 orbit changes | AGL, drop 37 | best 1,436 out of 5,000 in 20 s |

The pipeline itself is validated: b₀ evaluates to 0 zeros on 20,000 drop-37 samples through
both the compiled oracle and the orbit rows.

The verdict is **inconclusive, and the tool is the obstacle.** Mod-3 linear constraints are
Tseitin-hard for CDCL, and CP-SAT cannot even rediscover b₀ when layer 37 is dropped. In orbit
families one coefficient change moves b on a huge set of points: a single pair-orbit flip adds
e₂. So local search cannot stay near b₀ either. This repeats the earlier AGL WalkSAT stall
(156/793). The C₃₇⋊C₄, D₃₇ and C₃₇ families (K ≈ 520, 1,020, 2,014) were not run, since they are
strictly harder for the same masters.

What would work next: an F₃ Gaussian-elimination DFS in C, in the style of `core_scan`.
Branch on the value in {1, 2} of each new independent row, and prune on rows that are already
determined. Row orders need few new pivots, i.e. nested supports.

### Dual certificate: the linear F₃ certificate provably does not exist ([`qfixed_dual.py`](qfixed_dual.py))

Any valid b satisfies `1 − b² = δ₀` on `{0} ∪ Z`, and `1 − b²` has degree ≤ 8. The F₃ analogue
of a glued-flat certificate would be a μ supported on `{0} ∪ Z` that annihilates every
polynomial of degree ≤ 8, with μ(0) ≠ 0.

**No such μ exists.** Take

    P = Σ_{j≤8} (−1)^j e_j,   which equals [9 | |x|] on {0,1}³⁷.

P is symmetric of degree exactly 8. P(0) = 1, and P vanishes on all 17 layers, because their
weights cover every nonzero residue mod 9. So any annihilating μ has μ(0) = Σ μ P = 0. This is
checked exactly by the script, and it is ready to state in Lean: one symmetric polynomial and a
Lucas evaluation.

Consequences for any future certificate:
* **It must use the square structure of b²**, for example ±1 constraints on b from degree-≤ 4
  dependencies, glued nonlinearly. Linear algebra on `1 − b²` alone cannot work.
* **It must contain the point `1³⁷`.** b₀ is nonzero on all of Z except `1³⁷` (checked), so
  b₀ is valid on every point set that avoids it.
* **It is necessarily global**, not small-support. It must defeat b₀ and every structured
  family above. Near b₀ it costs at least 48 flips (face bound).

## Files

* `lincegar.py`: CEGAR engine.
* `k0lift.py`: attack 1.
* `qfixed.py`, `qfixed_ls.py`, `beval.c`: attack 2, positive side.
* `qfixed_dual.py`: attack 2, dual no-go.
* `core_runs/k0lift_27p10.txt`, `core_runs/qfixed_runs.txt`: logs.
