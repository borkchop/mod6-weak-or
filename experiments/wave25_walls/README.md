# Wave 25: finite records and exact obstructions on both sides of the mod-6 gap

No asymptotic bound moved. The weak-OR degree is still between `Ω(log N)` and
`O(√N)`, and no construction here gives a matching-vector constant `c > 1/2`.
This directory records verified finite records, exact obstructions, and the
programs that produced them. No Lean module is added.

All programs are C++17 (`-O3 -march=native`, `std::thread`). Every capture below
was rechecked by a standalone verifier that shares no code with the search and
prints `VERIFIED` and `TAMPER_REJECTED`. Any run that stopped at a time cap is
labelled `UNKNOWN`, never `UNSAT`.

## 1. `Z/6Z` matching vectors at m = 17, 18, 20

A family is a list of pairs `(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> = 0` and
`<u_i, v_j> ≠ 0` for `i ≠ j`.

`mvsearch.cpp` searches unions of `S_m` coordinate orbits. A pattern
`[a, b, [s1,t1], ...]` has background `(a, b)` and marks placed on distinct
coordinates. For `m ≥ 2k`, the inner products between two orbits depend only on
the partial matching of marks and on `m mod 6`, so compatibility is decided
exactly by a small DP. Maximum-weight cliques were found by local search and
proved optimal by branch and bound (`CLIQUE_OPTIMAL`) over all patterns with at
most 5 marks.

`mvinsert.cpp` then tests every pair `(u, v)` that differs from a constant
background in at most 2 coordinates. The sweeps are complete (exhaustive).

| m | C(m,5) | orbit optimum (≤ 5 marks) | after radius-2 insertion | file |
|---:|---:|---:|---:|---|
| 16 | 4,368 | 6,188 (reproduces PR #100) | — | `data/mv/m16_M6188_orbits.json` |
| 17 | 6,188 | 8,228 | **8,244** | `data/mv/m17_M8244_inserted.json` |
| 18 | 8,568 | 9,844 | **9,846** | `data/mv/m18_M9846_inserted.json` |
| 20 | 15,504 | **19,114** | 19,114 (no insertable pair) | `data/mv/m20_M19114_orbits.json` |

Orbit signatures:

- `m = 17`: `[5,4,[5,5]^5]` (size `C(17,5)`) and `[4,5,[1,5],[5,1],[5,1]]` (size `3·C(17,3)`)
- `m = 18`: `[0,5,[5,1]^5]`, `[2,5,[1,1]^3]`, `[3,4,[2,2],[5,5]]`, `[3,5,[4,4]^2]`, `[1,5]`
- `m = 20`: `[2,5,[1,1]^5]`, `[5,4,[1,5],[1,5],[5,1]]`, `[5,1,[4,2]^2]`

The 16 extra pairs at `m = 17` are a stabiliser-broken orbit: background
`(5,4)`, one mark `(1,3)` on the first 16 coordinates and the value `(0,1)` on
the last coordinate. One member of that orbit conflicts with the base and is
replaced by a single other pair. This is a block orbit of size `Θ(m)`.

Each signature is valid in every dimension `m ≥ 10` with the same `m mod 6`.
Rebuilt families at `m = 23` (38,962), `m = 24` (45,357) and `m = 26` (73,905)
were verified from scratch.

Checker: `python3 -I verify_mv.py data/mv/*.json`.

### Exact obstruction: bounded orbit weight

Take two placements of one pattern that agree on a set `L` of marks and are
disjoint elsewhere. Their inner product is `ip0 + Σ_{i∈L} s_i t_i`. Validity
needs this to be 0 only for `L` equal to all marks, so the sequence `(s_i t_i)`
is zero-sum free in `Z/6`. The Davenport constant of `Z/6` is 6. Hence every
valid orbit has at most 5 marks, for every `m ≥ 12`.

The same argument applies to orbits of any Young subgroup (several coordinate
blocks with independent backgrounds), whenever the blocks are large enough to
realise the placements. The enumeration confirms that there are no valid 6-mark
patterns at `m = 16, 17, 23, 24, 26`.

Every such orbit union therefore has size `O(m^5)`. These finite records do not
change the constant `c` in `exp(c (log m)^2 / log log m)`. Kronecker products of
families are not families over `Z/6`, because `<u_i, v_i> · x = 0` creates
off-diagonal zeros.

`mvblock.cpp` runs ruin and recreate over two- and three-block orbit unions,
seeded from the `S_m` optimum. On the splits 1+16, 2+15 and 8+9 at `m = 17` it
did not exceed 8,228 within the time cap.

## 2. Symmetric and multi-block covering

`sym_cover.cpp` is exhaustive over binary degree `d2 ≤ 7` and ternary degree
`d3 ≤ 12`. `tern_cover.cpp` gives exact pure-ternary maxima through
`d3 = 24`. The largest covering ratio is `λ = 19/10`, at `d3 = 9`. The ternary
run length jumps only at `d3 = 3^k` and is capped by the period `3^{k+1}`. This
agrees with the PR #151 barrier.

`mblock.cpp` searches weak-OR pairs that are symmetric within each of `r`
coordinate blocks. Each of `q` and `F` is a sum of products of block binomials
of total degree at most `D`, evaluated on the box of block weights. For a fixed
`F`, a binary partner is an `F_2`-linear system, solved exactly. Simulated
annealing on `F` starts from the lifted symmetric seed. Checker:
`verify_mblock.py`.

| D | symmetric N | verified block N | N/D² | blocks |
|---:|---:|---:|---:|---|
| 6 | 62 | 66 (reproduces PR #151) | 1.833 | 4+62 |
| 7 | 71 | 72 | 1.469 | 1+71, 2+1+69 |
| 8 | 80 | 81 | 1.266 | 1+80, 2+1+78 |
| 9 | 151 | **153** | 1.889 | 2+151, 1+2+150 |

At `D = 9`, splits into 2, 3 and 4 blocks reach the same `N`. At `N = 154`
and above, more blocks gave strictly worse best violation counts within the
time cap; that is a heuristic outcome, marked `UNKNOWN`. Nothing here shows
`N/D^2` growing with the number of blocks or reaching 2.

## 3. `d = 3`, `N = 28`: structured F-first elimination

`n28.cpp` takes a structured ternary cubic `F` with `F(0) = 0` and streams its
nonzero zeros, in weight order, into an incremental row-echelon basis over
`F_2`. The basis has 3,682 columns (58 words), one per degree-≤3 monomial.
Only independent rows are stored. When a row reduces to `0 = 1`, the rows that
combine to it form a circuit: an odd set `T` of zeros on which every degree-≤3
monomial has even count. That is a minimal dual certificate that no binary
cubic `q` pairs with `F`. If the basis stalls, an exact second phase scans
every zero against a particular solution, so a run can end in `CAPTURE`.

Families run (all non-symmetric):

- the N = 27 witness `e2 + 2e3` with an apex coordinate (`ext27`) and random
  monomial perturbations (`pert27`);
- three-block sums 9+9+10 and 8+10+10;
- invariants of the stabiliser of ∞ in `PSL(2,27)` on `PG(1,27)`;
- `Z_28`-circulant seeds.

`PSL(2,27)` itself is 3-homogeneous on 28 points, so its invariant cubics are
symmetric.

| family | F tested | UNSAT (certificate) | UNKNOWN (time cap) | CAPTURE |
|---|---:|---:|---:|---:|
| ext27 | 6 | 4 | 2 | 0 |
| pert27 | 34 | 32 | 2 | 0 |
| block3 (9+9+10) | 60 | 60 | 0 | 0 |
| block3 (8+10+10) | 60 | 60 | 0 | 0 |
| pslstab | 60 | 60 | 0 | 0 |
| cyclic | 60 | 60 | 0 | 0 |

There were no captures. `verify_n28.py` rechecked 276 certificates. It confirms
each zero from the coefficients, checks `|T|` is odd and every monomial moment
is even, and checks `F_2` rank `|T| − 1` (a circuit). Both tampers (drop a
point, flip a bit) are rejected: 276/276 VERIFIED, TAMPER_REJECTED.

The smallest circuit in the three-block, cyclic and stabiliser families has 15
points. It is always the punctured subcube `{0,1}^4 \ {0}` on 4 coordinates,
with every other coordinate 0. On that subcube `q` would have to equal `OR_4`,
which has `F_2` degree 4. The perturbed witnesses avoid this local
obstruction. Their smallest circuits have 23 points (`pert27`) and 1,017
points (`ext27`). The smallest certificate per family is in `data/n28_certs/`.

## 4. Lower-bound probe

`lbprobe.cpp` computes the exact `F_3` origin degree `K*(q)` of `Z(q)`. A
separator of degree `K*` yields a partner `F = 1 − P/P(0)` of degree `K*`, and
any partner has degree at least `K*/2`. The method is the punctured character
Gram matrix `G[S][T] = W(S xor T) mod 3`, followed by an exact kernel test.
`verify_lb.cpp` independently rechecks the results by direct row elimination in
the monomial basis.

Controls:

- parity gives `K* = ⌊N/2⌋`;
- `e2` at `N = 8` gives `K* = 2`.

For random cubics, `K* = 6` at `N = 12`. At `N = 14` every sample has
`K* > 6 = 2d`, so no degree-3 partner exists. Random zero sets behave like the
even-weight cube. The binding case for the lower bound is the most structured
`q`, where the symmetric cubic reaches `N = 27`.

## Replay

```bash
c++ -O3 -march=native -std=c++17 -pthread mvsearch.cpp -o mvsearch
./mvsearch 17 5 240 4 1 m17.json          # orbit optimum, then mvinsert for radius 2
python3 -I verify_mv.py data/mv/*.json
c++ -O3 -march=native -std=c++17 -pthread n28.cpp -o n28
./n28 block3a 4 300000 out.tsv certs 60 4 170
python3 -I verify_n28.py data/n28_certs/*.json
c++ -O3 -march=native -std=c++17 -pthread mblock.cpp -o mblock
./mblock 9 153 2 60 4 1 out 13124
python3 -I verify_mblock.py data/weakor_blocks/*.json
```
