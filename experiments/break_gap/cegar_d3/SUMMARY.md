# Degree-three joint search at N = 28

## Interchangeable cores

**Every N = 28 solution must have at most 13 interchangeable sites
in any one class.** The full 14+14 split is UNSAT by exhaustive
modulo-6 enumeration in 19.42 s. A larger interchangeable core contains
an interchangeable 14-set, so this also excludes every larger core.
At 13+15 both exact solvers timed out after 180 s. This split remains
open. No N = 28 witness was found.

The 19+7 validation gate at N = 26 passed in 9.09 s. Independent C++
verification found zero violations on all 67,108,863 nonzero inputs.
For 19+9 both full SAT runs agreed with the independent scan. Sorting
singleton profiles reduced the SAT time from 12.82 to 1.37 s. Ordered
SAT completed through 17+11. The separate scan decided the next three
splits. These are finite computational checks outside Lean.

Interchangeability includes mixed terms. Keeping only the core-only
coefficients fixed gives a broader family whose 21+7 probes timed out.
See [the complete runs](RUNS_21_7.md) and [the exact model and replay
instructions](CORE.md).

## Original flip search

**No N = 28 witness found. Any solution needs at least 72 coefficient
changes from (e₁ + e₂ + e₃, 2e₂ + e₃).** This excludes a neighborhood
of this seed only. The [argument and finite checks](BOUND.md) supply
cuts to the SAT master. The sampled rows alone do not prove UNSAT.
There is no Lean formalization of the new bound.

Both gates passed before the first N = 28 run. The standalone C++
verifier counted **0 / 1,023** violations at [N = 10](WITNESS_N10.json)
and **0 / 67,108,863** at [N = 26](WITNESS_N26.json). Both recovered
pairs are non-symmetric. The gates used coefficient equalities within
groups of sizes 2+1+1+6 and 1+25 respectively, leaving both fields
free within each profile. At N = 26 the result duplicates the first
input in the seed's weight. No coefficient ties were imposed at N = 28.
Twins are allowed throughout.

### Latest result for each budget

Q2 denotes (e₂, e₁), Q3 denotes (e₁ + e₂ + e₃, 2e₂ + e₃).
One flip changes one field's coefficient. Rows count active points
or gate profiles. See [all runs](RUNS.md) for earlier attempts,
clause counts and timings. Gate limits were 60 seconds each and
N = 28 runs had 30 seconds each.

| d | N | Seed | k | Status | Iterations | Rows | Wall s |
|--:|--:|:--|--:|:--|--:|--:|--:|
| 2 | 10 | Q2 | 33 | SAT | 16 | 63 | 0.0939 |
| 3 | 26 | Q3 | 601 | SAT | 11 | 34 | 2.9961 |
| 3 | 28 | Q3 | 1 | UNSAT | 1 | 28 | 0.2049 |
| 3 | 28 | Q3 | 2 | UNSAT | 2 | 44 | 0.3654 |
| 3 | 28 | Q3 | 4 | UNSAT | 2 | 44 | 0.3730 |
| 3 | 28 | Q3 | 6 | UNSAT | 2 | 44 | 0.3117 |
| 3 | 28 | Q3 | 8 | UNSAT | 2 | 44 | 0.4184 |
| 3 | 28 | Q3 | 12 | UNSAT | 2 | 44 | 0.4001 |
| 3 | 28 | Q3 | 24 | UNSAT | 2 | 44 | 0.3290 |
| 3 | 28 | Q3 | 32 | UNSAT | 2 | 44 | 0.3114 |
| 3 | 28 | Q3 | 48 | UNSAT | 2 | 44 | 0.3015 |
| 3 | 28 | Q3 | 69 | UNSAT | 2 | 44 | 0.3130 |
| 3 | 28 | Q3 | 70 | UNSAT | 2 | 44 | 0.3041 |
| 3 | 28 | Q3 | 71 | UNSAT | 2 | 44 | 0.2921 |
| 3 | 28 | Q3 | 72 | TIMEOUT | 13 | 236 | 30.0031 |
| 3 | 28 | Q3 | 96 | TIMEOUT | 32 | 540 | 30.0039 |
| 3 | 28 | Q3 | 256 | TIMEOUT | 23 | 396 | 30.0108 |
| 3 | 28 | Q3 | 601 | TIMEOUT | 36 | 604 | 30.0104 |

### Method and replay

The MiniCard master uses one binary flip and two mutually exclusive
signed ternary flips per support, under one joint budget. There are
28 + 378 + 3,276 = 3,682 nonconstant supports per field. Both
constants are fixed at zero. At least one coefficient must vary within
a degree. Shared XOR and mod-3 sums encode each point using only
supports contained in it.

The N = 28 pool starts with the all-ones violation and three points
at each weight 4, 8, 9, 12, 16, 18, 20, 24 and 27. Temporary support
restrictions help propose candidates and are released before any
UNSAT decision. Each candidate gets a complete four-thread bit-sliced
subset transform. Batches prioritize low-weight independent violations
and include samples across weights. The largest recorded N = 28 sweep
took 0.1672 s. Master solving dominated the timeouts.

From this directory, with Python 3.13 in a virtual environment and C++17,
run the following commands.

```sh
python -m pip install -r requirements.txt
make
python run.py                   # gates, then the full budget list
python test.py
python bounds.py
python check.py WITNESS_N10.json WITNESS_N26.json
```

For a shorter replay use `python run.py 4 6 8 71`. The JSON strings
contain all coefficients ordered by degree and then by lexicographic
support tuple. `check.py` decodes them for `verify.cpp`, which uses
integer sums over assignments to two halves and visits every nonzero
point. Verification needs only the Python and C++ standard libraries.
