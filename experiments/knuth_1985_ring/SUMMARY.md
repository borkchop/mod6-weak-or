# Summary: search for `M_7 < 864`

## Outcome

No valid 7-processor system with product `< 864` was found. The
published upper bound `M_7 ≤ 864` is unchanged.

The complete SAT encoding of every remaining class with product
`< 576` returned UNSAT on two independent solvers (Kissat 4.0.5 and
CaDiCaL 3.1.1). Combined with the four-binaries theorem, this is
computational evidence that

```
576 ≤ M_7 ≤ 864.
```

All seven remaining classes below 576 now have DRAT proofs accepted
by `drat-trim` with exit code 0, and LRAT files accepted by
`lrat-check` with exit code 0. `py/verify_m7_ge_576.py` rechecked
every proof. This is still a computational certificate, not a Lean
kernel proof. Proof files larger than GitHub's file limit are kept
locally and recorded by SHA-256 in `logs/proofs/MANIFEST.json`.
`cake_lpr` was not available on this machine; LRAT was produced by
`drat-trim -L` and checked by `lrat-check`.

No claim is made that `M_7 = 864`. Four product-576 classes timed
out at 7200 s. The other four product-576 classes were only given a
90 s CEGAR hunt. Products 640 through 800 remain open; selected
45-minute complete-SAT hunts at 648, 720 and 768 also timed out.

## Model

The search uses the central-daemon model of Aquino-Michaels v1.2,
matching `TokenRing.IsValidSelfStabilizingSystem`:

- ring of `n` sites, site `i` has `m_i` states;
- deterministic rule `f_i(left, self, right)`;
- privileged means the rule changes the site;
- central daemon fires one privileged site;
- valid iff the configuration graph has no sink and exactly one
  directed cycle, and every site moves on that cycle.

Two independent exhaustive verifiers (C++ and Python) accept the
published witnesses at `n = 3,4,5,6,7,8`. The Python verifier checks
the six properties directly on the recovered good cycle.

## Classes below 864

There are 820 ordered 7-tuples with `m_i ≥ 2` and product `< 864`.
386 of them have four cyclically consecutive 2-state sites and are
excluded by the four-binaries theorem. The remaining 434 tuples form
38 classes under rotation and reflection
(`data/vectors_n7_below_864.json`).

| Product | Classes | Status |
|---|---|---|
| 288 | 1 | DRAT and LRAT verified |
| 384 | 1 | DRAT and LRAT verified |
| 432 | 3 | DRAT and LRAT verified |
| 480 | 1 | DRAT and LRAT verified |
| 512 | 1 | DRAT and LRAT verified |
| 576 | 8 | open; template hunt found no witness |
| 648 | 4 | open; template hunt found no witness |
| 640–800 | 23 | open; 648, 720, 768 timeouts recorded |

## Search methods

1. Complete SAT with the rank encoding of `sat_valid_system.py`,
   reimplemented in `src/cnf.cpp`. Full bit width `⌈log2 P⌉`.
2. CEGAR: marked good cycle plus exhaustive blocking of bad cycles.
   CEGAR re-proved the small UNSAT cases and found witnesses at
   `n = 3,4,5,6`. It did not rediscover the known `n = 7` product-864
   witness in 600 s, and it did not find a witness below 864.
3. Local search and projections of the 864 witness. No valid system
   below 864.
4. Seeded SAT that froze projected 864 rules and freed three sites
   on `(3,2,2,2,3,3,3)` was UNSAT for that seed only.

## What would change the bounds

- A verified witness of product `< 864` would lower the upper bound.
- UNSAT of every remaining class of product `< 864` would give
  `M_7 = 864`.
- Timeouts decide nothing.

See `logs/complete_sat_n7.jsonl` and `logs/results_table.json`.
