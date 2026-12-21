# Wave 24A: non-symmetric Z/6Z matching vectors

A family of size `L` in dimension `m` is a pair of lists `U, V` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `scripts/verify_wave24a.py`. It rematerializes every orbit witness from its pattern list, checks every stored family on all `L^2` inner products, and then rejects three tampers per family. On the stored witnesses it printed:

```
VERIFIED 9/9
TAMPER_REJECTED 9/9
```

No asymptotic constant past `c = 1/2` was obtained. The `m = 6` witness of size 113 is checked in Lean 4 by `formal/wave24a`, with `lake build`, no `sorry`, and no `native_decide`. The larger orbit records are verified by the standalone pair checker only.

## Verified finite records

The comparison column is the mission baseline, which already includes the Wave 21C compressed square-orbit sizes. Every new family is non-symmetric.

| m | verified L | baseline L | construction |
|---:|---:|---:|---|
| 6 | 113 | 87 | translated-orbit union of unique size 112, plus one inserted pair |
| 8 | 266 | 238 | translated orbits |
| 9 | 387 | 378 | translated orbits |
| 10 | 605 | 570 | translated orbits |
| 11 | 957 | 825 | translated orbits |
| 12 | 1211 | 1155 | translated orbits |
| 13 | 2158 | 1573 | translated orbits |
| 14 | 3185 | 2093 | translated orbits |
| 15 | 4383 | 2730 | translated orbits |

The `m = 13` certificate is the union of

```
[0,5, five marks (1,1)]
[1,4, marks (1,1),(1,1),(5,5)]
[2,1, mark (1,3)]
```

of sizes `1287 + 858 + 13 = 2158`. The `m = 14` certificate is the union of

```
[2,5, five marks (1,1)]
[3,0, marks (1,1),(1,1),(5,5)]
[3,1, marks (1,2),(1,2)]
```

of sizes `2002 + 1092 + 91 = 3185`.

A translated orbit is a background pair `(a,b)` together with nonzero increment pairs placed on distinct coordinates. The search enumerates self-compatible orbits of support at most 5 and solves the weighted union problem. For `m = 5` the same unique-union search stopped at size 55, below the baseline 59. For `m = 7` it recovered size 196 and did not beat that baseline.

## Records that were reproduced and not beaten

The same orbit search recovered the Codex translated-orbit sizes `m = 16: 6188` and `m = 48: 1,732,985`. Support 6 did not enlarge the `m = 12..16` unions. Those two dimensions remain at the previously verified Codex values, which already sit above the mission table entries `4368` and `1,732,985`.

## Asymptotic search

In the normalization used by the current `c = 1/2` construction,

```
c = log L * log log m / (log m)^2 -> rho * u / (1+u)^2,
```

with `rho = k / d^2` and balanced alphabet exponent `u = 1`, one needs `rho > 2` to pass `c = 1/2`. Symmetric CRT slices are already known to approach `rho = 2`.

The following non-symmetric kernels were tested.

- Projective-plane incidence, affine Walsh rows, Maiorana-McFarland bent splits, field-trace tables, and Reed-Muller evaluation rows. The families that satisfied the matching-vector condition had size on the order of the dimension.
- Two-block and three-block weak-OR polynomials, symmetric inside each block and unrestricted across blocks. At degree 3 the best two-block size found was 27, matching the symmetric witness `q = e1+e2+e3` over `F_2` and `F = e2+2 e3` over `F_3`. That witness was rechecked for every length `N = 1..27` and fails at `N = 28`.
- One extra bit and two extra bits adjoined to that degree-3 witness, with all degree-at-most-3 cross terms that remain symmetric on the main block. No length 28 witness appeared.
- Direct CRT factorization of the new orbit Grams. The `F_2` and `F_3` ranks are already full, so the dimension does not drop.

These checks do not prove that every non-symmetric kernel has `rho <= 2`. They do show that the kernels named in the mission, and the finite records above, do not give a verified construction with `c > 1/2`.

## Reproduce

```bash
g++ -O3 -std=c++17 scripts/wave24a_orbit.cpp -o /tmp/wave24a_orbit
/tmp/wave24a_orbit 8 15 5
python3 scripts/wave24a_build.py
python3 scripts/verify_wave24a.py
g++ -O3 -std=c++17 scripts/wave24a_block.cpp -o /tmp/wave24a_block
/tmp/wave24a_block
cd formal/wave24a && lake build
```

The orbit search prints candidate unions. The stored witnesses are the unique materialized families, not the raw orbit-size sums. At `m = 5` and `m = 6` those two quantities differ, which is why the stored `m = 6` family is the unique union of size 112 together with one inserted pair.
