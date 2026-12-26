# Knuth 1985 Problem 4: search for `M_7 < 864`

This directory searches for a valid 7-processor self-stabilizing token
ring whose state product is strictly below the published upper bound
`M_7 ≤ 864`.

The model is the central-daemon model of Aquino-Michaels,
*Minimum State Products on Dijkstra's Token Ring* (v1.2): each site `i`
has `m_i ≥ 2` states and a deterministic rule `f_i(left, self, right)`;
a site is privileged when its rule changes its value; a central daemon
fires one privileged site. A system is valid when its configuration
graph has no sink and exactly one directed cycle, and every site moves
on that cycle. That criterion is equivalent to the six properties
liveness, mutual exclusion, closure, convergence, fairness, and
connectedness, and to `TokenRing.IsValidSelfStabilizingSystem` in
`lean-counterexample/`.

The reference repository is cloned read-only at
`/tmp/minimum-state-product` and is not part of this tree.

## Layout

| Path | Role |
|---|---|
| `src/ring.hpp` | Model, exhaustive verifier, witness I/O |
| `src/verify.cpp` | Independent C++ verifier |
| `py/verify.py` | Independent Python verifier of all six properties |
| `src/cnf.cpp` | Complete rank encoding (sound and complete at full bit width) |
| `src/decode_model.cpp` | Decode a SAT model and verify it |
| `src/cegar.cpp` | Incremental CEGAR with CaDiCaL |
| `py/cegar.py` | Python CEGAR prototype |
| `src/local_search.cpp` | Local search (did not find a witness) |
| `py/enumerate_vectors.py` | Dihedral classes with product `< 864` |
| `py/complete_sat.py` | Complete SAT decision of one class |
| `data/vectors_n7_below_864.json` | The 38 classes |
| `logs/` | Solver logs |
| `SUMMARY.md` | What was decided, and what remains open |

## Reproduce the checks

```
cd experiments/knuth_1985_ring
make
python3 py/enumerate_vectors.py
python3 py/verify.py /tmp/minimum-state-product/witnesses/witness_n7_p864.json
./bin/verify /tmp/minimum-state-product/witnesses/witness_n7_p864.json
python3 py/complete_sat.py 2,2,2,3 --solver kissat
python3 py/complete_sat.py 2,2,2,3,2,2,3 --solver kissat --timeout 60
python3 py/verify_m7_ge_576.py
```

The audit enumerates every 7-tuple with product `< 576`, removes the
four-consecutive-2s tuples, and rechecks the seven remaining DRAT
proofs. A fresh clone does not contain the proof binaries above
GitHub's file limit. Regenerate a missing proof with
`python3 py/generate_unsat_proof.py MS --root R --tag TAG --lrat`,
using the root recorded in `logs/proofs/MANIFEST.json`. The stored
`drat-trim` and `lrat-check` logs are the verification receipts.

A complete UNSAT answer with full rank width means that the state
vector admits no valid system. A timeout decides nothing. A SAT model
is accepted only after both independent verifiers pass.

## Claim policy

No new upper bound is claimed unless a witness with product `< 864`
passes both exhaustive verifiers. No new lower bound is claimed for a
product `P` unless every remaining class of product `< P` is UNSAT
under the complete encoding.
