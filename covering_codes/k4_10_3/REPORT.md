# K_4(10,3) search report

## Result

A covering code of size **747** in `Z_4^10` with covering radius 3 was constructed and independently verified.

| Check | Result |
|---|---|
| Witness | `witness_M747.txt` |
| Distinct codewords | 747 |
| Ambient space | 1,048,576 |
| Method A, radius-3 ball marking, uncovered | 0 |
| Method B, exact BFS distance, uncovered | 0 |
| Covering radius | 3 |
| Single-word deletion negative control | uncovered 908 by both methods |

This meets the requested acceptance threshold `M <= 831` and improves the 2004–2006 Bertolo–Di Pasquale–Santisi upper bound `K_4(10,3) <= 832`.

## Literature context, checked 2026-12-25

Kéri's tables still list the 2005 literature upper bound 832. The live Leaps in Bounds page for this cell records later checked constructions:

- 2026-12-18, Scott Brown: `K_4(10,3) <= 816`
- 2026-12-19, Shuaizhi Cheng: `K_4(10,3) <= 736`

The lower bound recorded there is 314 (Hashimoto, December 2026). The 747-word code in this folder is an independent construction. It is **not** a new world record against the checked 736-word certificate. The published 736-word and 816-word lists were not copied into this witness.

Maharaj, arXiv:2610.03760, gives the octacode as a 256-word `Z_4`-linear code of length 8 and Hamming covering radius 2, and reports that a search of `Z_4`-linear/additive coset unions found no further improvement on the open quaternary cells with `n <= 11`. The constructions below are therefore non-linear extensions of that octacode, plus unrestricted local search.

## Construction of the 747-word code

1. Generate the octacode from the generator matrix `[I_4 | A]` with

   ```
   A = [[1, 3, 1, 2],
        [1, 2, 3, 1],
        [1, 1, 2, 3],
        [2, 3, 3, 3]]
   ```

   Exhaustive distance checking confirms covering radius 2 on `Z_4^8`.

2. The direct sum with the radius-1 code `{00,11,22,33}` on the last two coordinates is a 1024-word covering of `Z_4^10`.

3. Deleting suffixes from that direct sum produced a verified 768-word code in which every octacode prefix keeps three of `{00,11,22,33}`.

4. A restricted CP-SAT model then allowed two prefix types:
   - a 2-set `{00,11}`
   - a 3-set consisting of one of `{00,11}` together with either `{22,33}` or `{23,32}`

   Successive feasible solutions had sizes 750, 748, and 747. The 747-word code has 21 prefixes of size 2 and 235 prefixes of size 3: `21*2 + 235*3 = 747`.

## Other lanes

**Lane 1, direct sum / Yates LNS / focused local search.**  
The truncated Yates transform matched brute-force ball counts on a random 200-word set (`engine yates-self-test`). One full transform took about 60–80 ms on this 4-core machine. Greedy Yates fill to size 900 still left 5,318 uncovered words. LNS from the 768-word and 750-word codes, followed by focused local search, reached a few hundred uncovered words at `M-1` and did not recover a covering. Dropping the weakest word of the 768-word code left 448 uncovered words; 30,000 local-search iterations did not repair them.

**Lane 2, symmetry orbits.**  
A C_10 orbit-union greedy sampler was started. After several minutes it had selected only a few dozen orbits and had not produced a covering of size `<= 831`. Translation-invariant `C_0 union C_1` search on the `4^9` quotient was not completed.

**Lane 3, composition classes.**  
Greedy addition of composition classes of size at most 2,520 reached `M = 2,924` with 851,176 of 1,048,576 words covered, then stopped at the size cap. Piecewise-constant composition seeds did not compete with the octacode suffix construction.

**Unrestricted suffix CP-SAT.**  
The 4,096-variable model with 946,176 covering constraints returned `UNKNOWN` at targets 735 and 767 within the allotted time. The 6-suffix palette model likewise returned `UNKNOWN` at target 767.

## Reproduction

```
cd covering_codes/k4_10_3
python3 verify_covering.py --self-test
python3 verify_covering.py witness_M747.txt
python3 verify_covering.py --negative-control witness_M747.txt
make
./engine uncovered witness_M747.txt
```

## Files

- `verify_covering.py` — independent verifier, self-test, deletion control
- `src/engine.cpp` — Yates transform, focused local search, LNS, suffix deletion
- `pattern_search.py` — structured octacode suffix model that produced `M = 747`
- `suffix_cpsat.py`, `palette_cpsat.py` — unrestricted and palette CP-SAT models
- `orbit_search.py`, `composition_search.py` — lanes 2 and 3
- `witness_M747.txt` — verified covering
