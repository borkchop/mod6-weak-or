# Search report: K_4(9,2)

## Claim

This run does **not** improve the upper bound. No code of size `M <= 1023`
passed `verify_covering.py`. The standing record remains

```
775 <= K_4(9,2) <= 1024.
```

The lower bound 775 is Gijswijt–Polak (2026). The upper bound 1024 is
Östergård (1999). Maharaj, arXiv:2610.03760 (September 2026), proves that the
octacode has Hamming covering radius 2, so `K_4(8,2) <= 256`. Extending that
code across a ninth coordinate reproduces `K_4(9,2) <= 1024` and does not
beat it. Maharaj's Corollary 9 likewise gives `K_4(9,2) <= 4^{5} = 1024`.

## Verification

`verify_covering.py` checks every one of the `4^9 = 262144` ambient words by
two independent methods:

1. radius-2 ball marking;
2. exact Hamming distance from multi-source BFS on the Hamming graph.

The built-in self-test covers a full-space code, a single-word non-cover, a
diagonal radius-1 cover of `Z_4^2`, and a deletion that must create holes.

Every seed below passed both methods with 0 uncovered words, and the deletion
negative control produced a positive uncovered count after removing a sole
coverer.

## Seeds of size 1024

| Seed | Construction | Covering radius | Deletion control |
| --- | --- | --- | --- |
| `seeds/octacode_n8_M256.txt` | Maharaj generator `[I_4 \| A]` | 2 in `Z_4^8` | 249 holes after deleting one word |
| `seeds/octacode_hkcs_n8_M256.txt` | HKCS octacode, first parity row `(3,1,2,1)` | 2 in `Z_4^8` | verified |
| `seeds/seed_octacode_ext_M1024.txt` | four octacode slices | 2 in `Z_4^9` | 224 holes |
| `seeds/seed_octacode_hkcs_ext_M1024.txt` | four HKCS octacode slices | 2 in `Z_4^9` | 224 holes |
| `seeds/seed_f4_linear_M1024.txt` | `F_4`-linear `[9,5]_4` from a 9-point saturating set in `PG(3,4)` | 2 | 196 holes |
| `seeds/seed_slice_perm_*_M1024.txt` | distinct coordinate/symbol permutations on the four slices | 2 | 140–184 holes |

The Maharaj octacode has Hamming minimum distance 4. Its Gray image has
binary minimum distance 6, matching the Nordstrom–Robinson code. The informal
matrix whose four parity rows are cyclic shifts of `(3,1,2,1)` is **not** the
octacode: that code has Gray distance 4 and covering radius 3. The HKCS
matrix, whose first row is `(3,1,2,1)`, is the octacode.

An `F_4`-linear seed exists because `ell_4(4,2) = 9`. One parity-check column
set found here is stored in `seeds/f4_parity_columns.txt`.

## Search

The C++ engine implements:

- Marosi Section 4 focused local search, with Lemma 3 sphere-loss evaluation,
  uncovered-list gain, Metropolis acceptance, and tabu reversal;
- Marosi Section 5 truncated Yates transforms computing exact `g(x)` and
  `ell(c)` in `O(n R 4^n)` time;
- LNS destroy-and-repair: weakest-plus-random deletion, Hamming-ball regions,
  and whole-slice deletion, followed by greedy Yates repair;
- simulated annealing over single-coordinate moves.

The Yates transform was checked against brute-force distance counts on
`Z_4^5`. The full engine recovered a verified radius-1 cover of `Z_4^3` of
size 8 from a random 12-word seed, so the search loop can close holes when a
smaller cover is reachable by these moves.

Three lanes were run on the four available cores.

### Lane 1. Direct step-down from M = 1024 seeds

Deleting the weakest word of a verified seed produced an `M = 1023` code whose
uncovered count equalled that word's sole-coverer number:

| Start seed | Holes after deletion | Best uncovered after LS + LNS + SA |
| --- | --- | --- |
| extended octacode | 224 | 224 |
| `F_4`-linear `[9,5]` | 196 | 196 |
| slice permutation 0 | 155 | 155 |
| slice permutation 1 | 143 | 143 |
| slice permutation with `ell = 140` | 140 | 140 |

Focused search, LNS, and annealing each returned to the deletion plateau.
On the 143-hole near-miss, every remaining codeword was the sole coverer of
at least 148 words. An exhaustive scan of best-gain replacements found no
improving 1-swap. Annealing ran about `1.7 * 10^7` to `2.2 * 10^7` moves per
lane and never reduced the hole count.

### Lane 2. Cross-slice permutation and switching

Applying distinct coordinate and symbol permutations to the four octacode
slices broke the uniform sole-coverer spectrum of the direct sum: `ell(c)`
ranged from 140 to 197 instead of being constantly 224. The permuted codes
still covered `Z_4^9`. After deleting the weakest word, local search again
stalled at the deletion plateau. The best near-miss of the run is the
`M = 1023` code obtained from the `ell = 140` seed: 140 uncovered words,
covering radius 3. It is **not** a covering code.

### Lane 3. Orbit unions

- `C_9` coordinate cycles: 29144 orbits. A greedy union of size 1018 left
  39801 words uncovered. Free LNS/LS polish reached 36041 uncovered at
  `M = 1023`.
- `PSL(2,8)` on the nine points of `PG(1,8)`: 684 orbits. A greedy union of
  size 1021 left 55776 words uncovered. Orbit local search did not improve
  that count.

Unrestricted greedy Yates construction from the empty code needed 2800 words
to cover `Z_4^9`, far above the structured seeds.

A partial-slice repair was also tried: keep three octacode slices (768 words)
and cover the 59136 deep holes of the omitted slice. Greedy placement of 255
words left 12672 holes, and LNS reduced that only to 12563. The resulting
`M = 1023` code is not a cover.

The same step-down obstruction appears one dimension down: deleting one
octacode word leaves 249 holes in `Z_4^8`, and search at `M = 255` returned
to those 249 holes.

## Conclusion

The octacode extension, the `F_4`-linear `[9,5]` code, and the slice-permuted
extensions are verified covering codes of size 1024 and radius 2. They
reproduce the 1999 upper bound. They do not beat it. Direct deletion of one
word leaves a positive hole set that the implemented local search, Yates LNS,
annealing, swap scans, orbit-union search, and partial-slice repair did not
close.

No file `witness_M<M>.txt` with `M <= 1023` is present, because no such
witness was verified.

## Reproduce

```bash
cd covering_codes/k4_9_2
python3 verify_covering.py --self-test
python3 construct_seeds.py --seed 1
make
./search --mode selftest
python3 verify_covering.py --n 8 --R 2 --code seeds/octacode_n8_M256.txt --expect-M 256
python3 verify_covering.py --n 9 --R 2 --code seeds/seed_octacode_ext_M1024.txt --expect-M 1024
python3 verify_covering.py --n 9 --R 2 --code seeds/seed_f4_linear_M1024.txt --expect-M 1024
```
