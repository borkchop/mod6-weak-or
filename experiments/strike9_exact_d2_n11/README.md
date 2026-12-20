# Strike 9: exact degree-2 ceiling at N = 11

**Verdict: PARTIAL CASE SPLIT.** The replayed classification says every
binary quadratic on 11 bits with zero constant has F3 origin degree at
least 5, which would prove `N*(2) = 10`. The N = 11 kill is not yet an
unconditionally verified theorem of this strike: the independent sieve
matched the exhaustive N = 10 survivor list on 180,000 of 1,182,004
Eulerian representatives, and the remaining representatives were sieved
only by the faster replay engine.

Certified lower bound, independently checked: **`N*(2) >= 10`**.
The N = 10 witness is [`witness_N10_e2.json`](witness_N10_e2.json):
`q = e2`, a non-symmetric degree-2 ternary partner, 0 violations on all
1,023 nonzero inputs. A tampered partner is rejected.

## What a degree-2 partner would require

A pair `(q, b)` of degree at most 2 with no nonempty common zero makes
`1 - b^2` an F3 origin separator of `Z(q)` of degree at most 4. Origin
degree at least 5 therefore kills every quadratic partner of that `q`.

On the full 11-cube, `e2` has origin degree 5 and a verified dual of
support 380. The same computation gives origin degree 4 for `e2` on 10
bits, matching the witness.

## Replay of the N = 11 classification

The cut model represents a 10-bit quadratic by an Eulerian graph on 11
vertices. `geng 10 | polar` produced **1,182,004** representatives, and
the orbit sum is **2^45**, the full labeled count.

The N = 10 sieve listed **4,410** graph-and-linear pairs. An independent
monomial-span test confirmed that every one of those 4,410 still has a
degree-4 separator. Twenty-four random omitted pairs had no separator,
and each omitted pair received a dual that [`verify.py`](verify.py)
accepted and then rejected after tampering.

Lifting every N = 10 survivor by splitting one cut vertex produced
99,348,480 extensions, of which 264,284 survived the merge-signature
filter. Canonical labeling left **39** representatives, stored in
[`q11.txt`](q11.txt). Every one of those 39 has origin degree 5. The
independent duals are in [`duals_n11.json`](duals_n11.json): 39
certificates, 562 moments each, all accepted, all tampered copies
rejected.

No N = 11 quadratic with origin degree at most 4 was found by this
replay, by 40 random forms, by the structured families in the session
log, or by a short hill-climb from `e2`.

## Independent coverage, and the remaining gap

[`sieve.cpp`](sieve.cpp) is an independent N = 10 sieve. It matched the
replay sieve on:

* `e2` and 12 survivor graphs, against a direct 1,024-linear check for `e2`
* the first 50,000 Eulerian representatives
* two further 20,000-representative slices
* four stride-16 shards of 45,000 representatives each, **180,000**
  representatives in all

That is 180,000 / 1,182,004 of the N = 10 representatives. The other
representatives were classified only by the replay sieve. Until the
independent sieve finishes the same list, the statement
`o(Z(q)) >= 5` for every 11-bit quadratic remains a replayed
computation, not a fully independent certificate.

The 39 duals do independently kill those 39 forms. They do not by
themselves prove that every other 11-bit quadratic reduces to this list.

## Search for a low origin degree

Checked directly, all with origin degree at least 5:

* `e2`, the full parity form, and a single-variable linear form
* cycle, circulant, complete bipartite `K_{5,6}`, Turán `T(11,3)`,
  matching-plus-isolate, two cliques, and the complement of an 11-cycle
* 40 random quadratics
* a hill-climb from `e2` that never produced a degree-4 separator

These samples agree with the replay. They are not an exhaustive proof.

## Replay

Each command is capped at 180 seconds. `NAUTY` must point at a built
nauty 2.8.9 tree.

```sh
cd experiments/strike9_exact_d2_n11
python3 -B verify.py --pair witness_N10_e2.json --n 10 --d 2 --tamper
python3 -B verify.py --dual duals_n11.json --n 11 --k 4 --tamper
python3 -B verify.py --dual sample_kill_duals.json --n 10 --k 4 --tamper
g++ -O3 -std=c++17 fast_sep.cpp -o /tmp/fast_sep
/tmp/fast_sep 11 4 < q11.txt
```

The full classification replay is [`run.sh`](run.sh). The independent
sieve is slower than the replay sieve, so a complete independent pass
needs more shards than the 180-second cap allowed in this session.

## Verdict line

**PARTIAL CASE SPLIT.** `N*(2) >= 10` is witnessed and verified. The
replayed enumeration reports no 11-bit quadratic of origin degree at
most 4, and the 39 terminal duals check, but the independent sieve has
not yet reclassified every N = 10 representative.
