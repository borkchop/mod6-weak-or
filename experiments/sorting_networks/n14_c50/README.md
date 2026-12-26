# n = 14, 50-comparator sorting-network search

Round 3 attack on the 1970 Floyd–Knuth / Green upper bound
`S(14) ≤ 51`. A verified 50-comparator network would prove `S(14) = 50`,
matching the 2026 lower bound `S(14) ≥ 50`.

## What is here

* `eval.hpp` / `eval_fast.hpp` — AVX2 bit-parallel 0-1 evaluator. All 16,384
  Boolean inputs are packed into 256 `uint64_t` planes on each of 14 wires.
* `search.cpp` — OpenMP island-model simulated annealing with 1-/2-/3-gate
  substitutions, window reversal/shuffle, comparator relocation, gate 20–30
  prefix/suffix crossover, and wire-permutation-aligned crossover.
* `repair.cpp` — exhaustive 1- and 2-gate repair plus sampled 3-gate repair.
* `sat_finish.cpp` — prefix-fixed CaDiCaL CEGAR suffix completer. Fired only
  from a ≤3-failure candidate.
* `verify.cpp` / `verify.py` — independent scalar checkers over all 16,384
  inputs. Neither uses the AVX evaluator.

## Build

```bash
make
```

Requires a C++17 compiler with AVX2 and OpenMP, and `cadical` on `PATH` for
the SAT finish gate.

## Run

```bash
./search --seconds 600 --seed 1 --outdir witnesses
./repair data/repair_best.json
python3 verify.py witnesses/<file>.json
./verify witnesses/<file>.json
```

If a 0-failure 50-comparator network is found it is written to
`witness_n14_c50.json` and must be confirmed by both verifiers.

## Seeds and dead ends

The known 51-comparator network has 187 distinct outputs after gate 26.
Deleting comparator 33 yields a 50-gate network with 6 failing inputs.
That seed is locally optimal under exhaustive 1- and 2-gate substitution
and under two million sampled 3-gate substitutions.

Tight prefixes with about 112 distinct outputs at gate 26 were already
ruled out in earlier rounds. Soft-diversity seeding therefore keeps
prefixes with 150–250 distinct outputs at gate 26, together with fresh
asymmetric whole-network starts.

Witnesses with at most 6 failing inputs are stored under `witnesses/`.

## Round 3 outcome

No 50-comparator sorter was found. The best verified networks have:

* 6 failing inputs out of 16,384
* 16,378 sorted inputs
* 17 distinct outputs
* 2 bad output classes
* 187 or 167 distinct outputs at gate 26

The 6-failure seed is the known 51-comparator network with comparator 33
deleted. It is locally optimal under exhaustive 1- and 2-gate substitution.
Island SA ran 109,894,052 evaluations in 1,800 seconds and did not improve
the failing-input count. Prefixes of length 40, 42, 44 and 46 from the best
witnesses are UNSAT for a completing suffix. Both `verify.cpp` and
`verify.py` independently confirm the 6-failure counts on all 16,384 inputs.

Exact figures are in `data/round3_results.json`. Codex Round 3 can seed from
`witnesses/` and `data/best_le6.json`.
