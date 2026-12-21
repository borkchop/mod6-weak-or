# Wave 28G: graph-invariant weak-OR pairs

Inputs are the edges of `K_v`, so `N = binom(v, 2)`. An `S_v`-invariant
polynomial of degree at most `d` is a linear combination of subgraph counts
for isomorphism types with at most `d` edges.

## Verdict

No `o(sqrt N)` construction was obtained. No new finite record was captured.

* Degree 3, `N = 28` (`K_8`): exhaustive census of all `2^8 * 3^8 = 1,679,616`
  invariant coefficient pairs found **0** weak-OR pairs. The same instance is
  UNSAT for the CEGAR encoding. Because an invariant pair on `K_v` restricts
  to an invariant pair on `K_8`, the same degree-3 family is impossible for
  every `v >= 8`.
* Degree 4: invariant pairs exist at `N = 15, 21, 28, 36`. The `N = 36` pair
  matches the standing degree-4 record and does not beat it. The `N = 45`
  (`K_10`) CEGAR run hit the wall-clock cap with neither a witness nor an
  UNSAT certificate.
* The standing records remain degree 3 at `N = 27` and degree 4 at `N = 36`.

## Replay

```
python3 experiments/wave28g/verify_wave28g.py
```

The checker prints `VERIFIED`, `TAMPER_REJECTED`, and `BBR_SANITY_OK`.
