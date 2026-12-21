# Wave 43A: graph-structured CRT weak-OR gadgets

This note records a search for mod-6 weak-OR pairs whose polynomials are built
from graph and hypergraph invariants, rather than from block-symmetric weight
lattices.

A pair `(q, F)` is weak-OR of degree `d` on `N` Boolean variables when `q` is
multilinear over `F_2`, `F` is multilinear over `F_3`, both have degree at most
`d` and value `0` at the origin, and no nonempty input is a common zero.

Standing ceilings used here:

| degree | standing `N` | source |
|---:|---:|---|
| 3 | 27 | symmetric pair |
| 4 | 36 | symmetric pair |
| 5 | 53 | symmetric pair |
| 6 | 66 | two-block pair on blocks `(4, 62)` |

## Ansatz

Coordinates are vertices. For a graph `G` the searched features are the
induced counts

```
|S|,  e_G(S),  t_G(S),  wedge_G(S),  K4_G(S)
```

and, when a second graph or the complement is present, the corresponding
counts on that graph. A projective-plane instance also uses the number of
contained lines. A polynomial is a linear combination of those counts, with
the Boolean multilinear reductions of `|S|^2` and `|S| * e_G(S)` included in
one product family.

This is strictly outside a single Hamming-weight lattice whenever the edge
count is not a function of `|S|`. Complete graphs recover the symmetric
lattice and are used only as a calibration.

## Search result

`search.cpp` enumerates the Boolean cube for every scanned instance with
`N <= 29`, collects the realized feature tuples, and tests every coefficient
tuple in the listed feature space. A feature hit is accepted only after the
realized monomials are checked on the full cube.

The completed scan contains 40 family rows. The only hits are the three
complete-graph calibrations at `N = 27`, degree 3. In particular:

- `K_28`, Paley graphs of orders 13 and 17, cycles, Kneser graphs `K(7,2)`
  and `K(8,2)`, the `4 x 7` grid, the 14-prism, and the circulant
  `Circ(28; 1,2,7)` produced no degree-3 weak-OR pair in the scanned feature
  spaces.
- No scanned graph family reached `N = 28` at degree 3, so the standing
  ceilings `27, 36, 53, 66` were not beaten.
- No parameterized graph family with `N(d) / d^2 -> infinity` was found.
  The degree therefore remains compatible with `d = Theta(sqrt(N))` on the
  instances that were checked. This wave does not prove `d = o(sqrt(N))`.

The wall-clock cap stopped the run before Paley order 29, the remaining
circulants of orders 27 to 29, the bipartite bilinear scans, and the
projective-plane incidence graphs. Those unfinished rows are not claimed
UNSAT.

## Replay

```bash
g++ -O3 -std=c++17 -o /tmp/wave43a_search experiments/wave43a_graph_crt/search.cpp
g++ -O3 -std=c++17 -o /tmp/wave43a_verify experiments/wave43a_graph_crt/verify.cpp
/tmp/wave43a_verify .
```

The verifier reloads raw monomial coefficients, evaluates them on the full
cube when `N <= 29`, checks the standing weight-lattice seeds, and rejects a
one-coefficient tamper. It prints `VERIFIED`, `TAMPER_REJECTED`, and
`CAPTURE no` when no frontier witness is present.

No Lean file is added.
