# Wave 24B: non-symmetric mod-6 weak-OR search

No verified capture. This branch does not contain a degree-3 witness on 28 points, a degree-4 witness on 37 points, a degree-7 witness on 78 points, or a family whose degree grows slower than `O(sqrt N)`.

The standalone checker is `python3 scripts/verify_wave24b.py`.

## What was checked

* The Wave 21C / Lean degree-3 seed `q = e1+e2+e3`, `F = e2+2 e3` is a weak-OR pair on `N = 27` and fails on the same coefficients at `N = 28`. The cube checker enumerates every input by a Möbius transform.
* `S_8`-invariant degree-3 polynomials on the 28 edges of `K_8` were enumerated exhaustively: 8 orbits, `256 × 6561` coefficient pairs, 12346 unlabeled graphs. No witness.
* `S_7`-invariant degree 3 on `K_7` (`N = 21`) has a witness, below the symmetric record `N = 27`.
* CEGAR on bipartite `K_{4,7}`, cyclic `Z_28`, and unrestricted degree-3 coefficients at `N = 28` stayed UNKNOWN inside the time budget. Those runs are not UNSAT proofs.
* An `S_9`-invariant degree-4 search on `K_9` plus one extra bit (`N = 37`) did not produce a verified witness. A provisional UNSAT from a 16-bit feature overflow on dense graphs was discarded.

Symmetric mod-6 OR degree remains the BBR `Theta(sqrt N)` baseline. Dropping symmetry in the families that finished did not beat the finite records `d = 3, N = 27`, `d = 4, N = 36`, or `d = 7, N = 77`.

## Reproduce

```bash
python3 scripts/verify_wave24b.py
```
