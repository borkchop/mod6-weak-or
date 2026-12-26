# Verified records

This note lists independently checked lower bounds and constructions. A number
appears here only if it was recomputed from stored witnesses in this repository
and the cited checker printed `VERIFIED` together with `TAMPER_REJECTED`, or
the claim is a Lean theorem already merged to `main`.

Replay date for the computational checkers: 21 December 2026. Each checker was
run from a detached worktree of the cited branch, with a 180-second cap.

Lean status for the theorems already on `main`: the sources are present at
commit `08f772a`. This documentation pass did not re-run `lake build`, because
the Lean toolchain is not installed in the checking environment. Those Lean
claims are cited by theorem name and merge commit.

No literature-priority claim is made. A stored family of size `M` in dimension
`m` is a lower bound on the largest `Z/6Z` matching-vector family of that
dimension.

## How to read the status column

| Status | Meaning |
|---|---|
| `VERIFIED` + `TAMPER_REJECTED` | Standalone checker recomputed the stored witness and rejected a deliberate corruption. |
| Lean on `main` | Theorem is in the merged Lean development. |
| Written argument | The asymptotic statement is proved in prose in the cited note. Finite instances of the same construction were checked computationally. The asymptotic statement itself is not Lean-formalized. |
| Open | Not established by a stored witness, a passed checker, or a Lean theorem on `main`. |

## 1. Asymptotic `Z/6Z` matching-vector constant

Normalization used in the cited note:

```
|F| = exp( (c - o(1)) (log m)^2 / log log m )
```

with natural logarithms.

| Claim | Status | Source |
|---|---|---|
| Along a sequence of dimensions, the unrestricted-residue construction gives `c -> 1/2`. | Written argument. Finite BBR instances of the same construction: `VERIFIED 10/10`, `TAMPER_REJECTED 10/10`. | Branch `codex/muse-mv-amplification-breaker`, commit `39a4360c4fa9e2cc62729caad4c9663114cd5b8c`, note [`docs/muse_mv_amplification.md`](https://github.com/borkchop/mod6-weak-or/blob/codex/muse-mv-amplification-breaker/docs/muse_mv_amplification.md). Checker: `python3 scripts/verify_muse_mv.py`. |
| For every sufficiently large dimension budget, padding gives `c >= 3/10 - o(1)`. | Written argument in the same note. Not Lean-formalized. | Same commit and note. |
| Short outer test with `A = 2^a`, `B = 3^j` uses block length `W = A(2B+1) - 1`, equivalently `W+1 = 2^a (2*3^j + 1)`. | The identity is the short-row parameter choice in the same note. The ten stored BBR records include the short rows `(A,B,W) = (2,1,5)`, `(4,3,27)`, `(8,9,151)`, `(16,9,303)`, `(32,27,1759)`. | Same commit. Lift records: `experiments/muse_mv/lifts.jsonl`. |
| A separate Claude branch or commit in this repository stating `W+1 = 2^a(2*3^j+1)`. | Open. No such branch, commit, or markdown file was found on the fetched remotes. | Remote branch list after `git fetch origin --prune`. |
| Lean formalization of `c -> 1/2` or `c >= 3/10 - o(1)`. | Open. | No Lean file for this construction is on `main` or on `39a4360`. |
| An upper bound proving that `1/2` is optimal, or a matching-vector family with a larger verified constant. | Open. | Wave 20C, [PR #83](https://github.com/borkchop/mod6-weak-or/pull/83), recorded no asymptotic break before this later construction. |

The published comparison constants quoted in earlier notes (`1/9`, `1/4`, and
related readings of Grolmusz and Kutin) are literature statements. They are
not re-proved here.

### Finite BBR instances checked on `39a4360`

The checker printed `BBR VERIFIED 10/10 TAMPER_REJECTED 10/10`. Each row is a
stored parameter tuple `(A, B, variant, k, alphabet)`. Variant `0` is the short
row `k = A(2B+1)-1`. Variant `1` is the long row `k = 3AB-1`.

| A | B | variant | k | alphabet | stored binary rank | stored ternary rank |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | short | 5 | 7 | 1 | 216 |
| 2 | 1 | long | 5 | 7 | 1 | 216 |
| 4 | 3 | short | 27 | 7 | 3 | 4,512,192 |
| 4 | 3 | long | 35 | 7 | 5 | 10,047,456 |
| 8 | 9 | short | 151 | 49 | 9 | 1,268,666,560,531,908,130,814,262 |
| 8 | 9 | long | 215 | 49 | 17 | 15,699,109,189,920,973,438,414,134 |
| 16 | 9 | short | 303 | 49 | 9 | (stored; 34 decimal digits) |
| 16 | 9 | long | 431 | 49 | 17 | (stored; 61 decimal digits) |
| 32 | 27 | short | 1759 | 49 | 27 | (stored; 107 decimal digits) |
| 32 | 27 | long | 2591 | 7 | 53 | (stored; 154 decimal digits) |

The exact ranks and family sizes are in `experiments/muse_mv/lifts.jsonl` on
commit `39a4360`. The short-row identity `k+1 = A(2B+1)` holds for every short
row in that file.

## 2. Finite unrestricted `Z/6Z` matching-vector records

Best verified size currently stored for each dimension. Larger later families
supersede earlier verified families of the same dimension.

### Dimensions 5 through 16

| m | best verified M | Source | Checker status |
|---:|---:|---|---|
| 5 | 59 | `experiments/muse_mv/bases/nonsym_m5.json` on `39a4360` | Direct Gram check in this pass; muse checker `BASES VERIFIED 20/20 TAMPER_REJECTED 20/20` |
| 6 | 87 | `experiments/muse_mv/bases/nonsym_m6.json` on `39a4360` | Same |
| 7 | 196 | `experiments/muse_mv/bases/nonsym_m7.json` and `sym_m7.json` on `39a4360`; also Wave 19A `best_m7.json` | Same; Wave 19A `VERIFIED 9/9 TAMPER_REJECTED 9/9` |
| 8 | 238 | CRT compression of the Wave 15B family of size 238, stored on `wave21c` commit `c2b6a4a` as `crt-compress-m8` and `crt-orbit-m8` | Wave 21C `VERIFIED 20/20 TAMPER_REJECTED 20/20`; independent Gram check of the stored vectors |
| 9 | 378 | `c2b6a4a`, `crt-compress-m9` / `crt-orbit-m9` | Same |
| 10 | 570 | `c2b6a4a`, `crt-compress-m10` / `crt-orbit-m10` | Same |
| 11 | 825 | `c2b6a4a`, `crt-compress-m11` / `crt-orbit-m11` | Same |
| 12 | 1,155 | `c2b6a4a`, `crt-compress-m12` / `crt-orbit-m12` | Same |
| 13 | 1,573 | `c2b6a4a`, `crt-compress-m13` / `crt-orbit-m13` | Same |
| 14 | 2,093 | `c2b6a4a`, `crt-orbit-m14` | Same |
| 15 | 2,730 | `c2b6a4a`, `crt-orbit-m15` | Same |
| 16 | 6,188 | translated orbit capture on `39a4360`, `experiments/muse_mv/captures.jsonl` | Muse checker `ORBITS VERIFIED 113/113 TAMPER_REJECTED 226/226` |

Wave 19A also stores a verified family of size 4,368 in dimension 16
(`best_m16.json`, commit `f0e5557`, [PR #80](https://github.com/borkchop/mod6-weak-or/pull/80)).
Wave 21C stores a verified family of size 3,500 in dimension 16
(`crt-orbit-m16`, [PR #85](https://github.com/borkchop/mod6-weak-or/pull/85)).
Both remain valid lower bounds. The current best verified size at dimension 16
is 6,188.

Earlier verified unrestricted sizes that are now below the table above include
Wave 15B sizes 50, 90, 147, 238, 378, 570, 825, 1,155, 1,573 in dimensions
6 through 14 ([PR #69](https://github.com/borkchop/mod6-weak-or/pull/69),
commit `a6cfa0b`, `VERIFIED 10/10 TAMPER_REJECTED 10/10`) and Wave 19A sizes
56, 84, 196, 170, 280, 255, 792, 4,368 in dimensions 5, 6, 7, 8, 9, 10, 12, 16.

The muse bases also store symmetric families of sizes 50, 80, 196, 192 in
dimensions 5, 6, 7, 8. Those are verified, and they are smaller than the
unrestricted records in dimensions 5, 6 and 8.

### Orbit records, dimensions 16 through 128

All 113 captures are stored in `experiments/muse_mv/captures.jsonl` on commit
`39a4360`. The muse checker verified every capture by exact orbit partitions
and printed `ORBITS VERIFIED 113/113 TAMPER_REJECTED 226/226`. This pass also
recomputed every stored size from the falling-factorial orbit formula.

| m | M | m | M | m | M | m | M |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 6,188 | 44 | 1,126,686 | 72 | 14,058,853 | 100 | 79,208,745 |
| 17 | 8,228 | 45 | 1,264,374 | 73 | 15,206,995 | 101 | 79,708,695 |
| 18 | 9,844 | 46 | 1,533,939 | 74 | 16,305,937 | 102 | 83,478,824 |
| 19 | 14,554 | 47 | 1,582,584 | 75 | 17,462,040 | 103 | 88,071,901 |
| 20 | 19,114 | 48 | 1,732,985 | 76 | 19,757,815 | 104 | 92,514,188 |
| 21 | 24,360 | 49 | 1,962,205 | 77 | 19,977,265 | 105 | 97,123,131 |
| 22 | 33,649 | 50 | 2,178,785 | 78 | 21,196,176 | 106 | 106,308,566 |
| 23 | 38,962 | 51 | 2,411,586 | 79 | 22,774,831 | 107 | 106,904,021 |
| 24 | 45,357 | 52 | 2,869,685 | 80 | 24,289,656 | 108 | 111,690,667 |
| 25 | 60,055 | 53 | 2,939,963 | 81 | 25,877,637 | 109 | 117,458,182 |
| 26 | 73,905 | 54 | 3,191,608 | 82 | 29,034,396 | 110 | 123,044,977 |
| 27 | 89,532 | 55 | 3,557,521 | 83 | 29,310,039 | 111 | 128,830,263 |
| 28 | 118,755 | 56 | 3,904,516 | 84 | 30,977,759 | 112 | 140,364,532 |
| 29 | 129,717 | 57 | 4,274,943 | 85 | 33,097,912 | 113 | 141,066,940 |
| 30 | 147,872 | 58 | 5,006,386 | 86 | 35,136,977 | 114 | 147,063,060 |
| 31 | 183,427 | 59 | 5,103,913 | 87 | 37,267,929 | 115 | 154,216,978 |
| 32 | 216,752 | 60 | 5,501,043 | 88 | 41,507,642 | 116 | 161,156,538 |
| 33 | 253,737 | 61 | 6,057,178 | 89 | 41,848,334 | 117 | 168,330,240 |
| 34 | 324,632 | 62 | 6,586,353 | 90 | 44,078,764 | 118 | 182,637,273 |
| 35 | 344,267 | 63 | 7,148,043 | 91 | 46,869,004 | 119 | 183,458,730 |
| 36 | 386,023 | 64 | 8,259,888 | 92 | 49,558,054 | 120 | 190,880,285 |
| 37 | 459,244 | 65 | 8,390,928 | 93 | 52,360,674 | 121 | 199,656,655 |
| 38 | 527,953 | 66 | 8,989,124 | 94 | 57,940,519 | 122 | 208,181,105 |
| 39 | 603,213 | 67 | 9,801,430 | 95 | 58,355,764 | 123 | 216,979,380 |
| 40 | 749,398 | 68 | 10,576,754 | 96 | 61,280,625 | 124 | 234,531,275 |
| 41 | 781,378 | 69 | 11,395,764 | 97 | 64,888,441 | 125 | 235,484,525 |
| 42 | 864,732 | 70 | 13,019,909 | 98 | 68,371,905 | 126 | 244,571,776 |
| 43 | 999,664 | 71 | 13,191,374 | 99 | 71,993,790 | 127 | 255,232,027 |
|  |  |  |  |  |  | 128 | 265,598,656 |

Highlighted values from that table: `m = 48` gives `1,732,985`, `m = 64` gives
`8,259,888`, and `m = 128` gives `265,598,656`.

### Restricted residue sets

These families keep every off-diagonal inner product inside the named set.
Sizes were recomputed from the stored patterns, and the muse checker printed
`RESTRICTED VERIFIED 15/15 TAMPER_REJECTED 15/15`. Direct Gram checks of the
materialized orbit vectors are part of that checker.

`S = {1,3,4}`, file `experiments/muse_mv/s134.jsonl` on `39a4360`:

| m | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| M | 49 | 56 | 72 | 90 | 110 | 122 | 169 |

`S = {1,3,4,5}`, file `experiments/muse_mv/s1345.jsonl` on `39a4360`:

| m | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| M | 49 | 56 | 84 | 102 | 165 | 187 | 299 |

The requested restricted records are the first of those tables at `m = 6`
(`M = 49`) and the second at `m = 12` (`M = 299`).

Wave 18A also stores a verified `S = {1,3,4}` family of size 35 in dimension 6
([PR #75](https://github.com/borkchop/mod6-weak-or/pull/75), commit `b24c52a`,
`VERIFIED 18/18 TAMPER_REJECTED 18/18`). That family is smaller than the later
size-49 family.

## 3. Mod-6 weak-OR records

A weak-OR pair of degree `d` on `N` points is a lower bound on the largest
such `N`, and therefore an upper-bound witness for the mod-6 weak-OR degree
only in the finite sense that degree `d` still works at that `N`. None of the
computational rows below is a Lean theorem unless the status column says so.

| Degree d | Best verified N | What was checked | Status | Source |
|---:|---:|---|---|---|
| 3 | 27 | Lean: `deg3_sym_witness_27`, pair `q = e1+e2+e3`, `F = 2 e2 + e3`. Independent weight check in this pass: no common zero on weights `1..27`, and weight 28 is a common zero of that pair. | Lean on `main`, merge `898bda1` ([PR #20](https://github.com/borkchop/mod6-weak-or/pull/20)) | `Mod6WeakOR/Deg3SymKill.lean` |
| 3 | 27 | Wave 21C pair `c2 = (1,1,1)`, `c3 = (0,1,2)`, enumerated on all `2^27 = 134,217,728` inputs. Wave 18A independently rechecked a symmetric degree-3 maximum of `n = 27`. | `VERIFIED` + `TAMPER_REJECTED` | [PR #85](https://github.com/borkchop/mod6-weak-or/pull/85), commit `c2b6a4a`; [PR #75](https://github.com/borkchop/mod6-weak-or/pull/75), commit `b24c52a` |
| 4 | 36 | Symmetric CRT pair, weight check, and full cubes for `n = 12..24`. Wave 18A rechecked symmetric maximum `n = 36`. Wave 20B rechecked a stored `d = 4`, `N = 36` seed. | `VERIFIED` + `TAMPER_REJECTED` | PR #85; PR #75; [PR #84](https://github.com/borkchop/mod6-weak-or/pull/84) |
| 5 | 53 | Symmetric CRT pair, weight check. Wave 18A rechecked symmetric maximum `n = 53`. | `VERIFIED` + `TAMPER_REJECTED` | PR #85; PR #75 |
| 6 | 66 | Lean two-block pair on blocks `(4, 62)`: `exists_weakORPair_d6_n66`. | Lean on `main`, commit `28f115a` ([PR #28](https://github.com/borkchop/mod6-weak-or/pull/28)) | `Mod6WeakOR/TwoBlockRecords.lean` |
| 6 | 62 | Symmetric CRT / BBR-symmetric maximum. This is a verified symmetric record. It is smaller than the Lean two-block record `N = 66`. | `VERIFIED` + `TAMPER_REJECTED` | PR #85; PR #75 |
| 7 | 77 | Lean two-block pair on blocks `(6, 71)`: `exists_weakORPair_d7_n77`. Wave 20B rechecked the stored `(6, 71)` seed and printed `VERIFIED 15/15`, `TAMPER_REJECTED 15/15`, `CAPTURES 0`. | Lean on `main`, commit `28f115a`; computational recheck on PR #84 | `Mod6WeakOR/TwoBlockRecords.lean`; `witnesses/wave20b/seeds/lean_d7_6_71.json` |
| 7 | 71 | Symmetric CRT maximum. Smaller than the Lean record `N = 77`. | `VERIFIED` + `TAMPER_REJECTED` | PR #85 |
| 8 | 84 | Lean two-block pair on blocks `(4, 80)`: `exists_weakORPair_d8_n84`. | Lean on `main`, commit `28f115a` | `Mod6WeakOR/TwoBlockRecords.lean` |

Wave 21C printed:

```
VERIFIED 20/20
TAMPER_REJECTED 20/20
MV_VERIFIED 15/15
WEAKOR_VERIFIED 5/5
```

and, for the degree-3 pair, `FULLCUBE_OK N=27 points=134217728`.

No verified pair on this repository currently gives `d = 4` at `N = 37` or
`d = 7` at `N = 78`. PR #84 records that search as having no capture.

## 4. Code-length upper bounds `f_M(N)`

`f_M(N)` is the least length of a binary linear code of dimension `N` whose
nonzero weights avoid multiples of `M`. Every number below is an upper bound
from an explicit generator matrix.

### Best verified `f_18` bounds used in the scoreboard

| Bound | Length | Source | Checker |
|---|---:|---|---|
| `f_18(24) <= 56` | 56 | Cyclic `[56,24]` code, [PR #76](https://github.com/borkchop/mod6-weak-or/pull/76), commit `f3c91af`, witness `cyclic-56-24` | `VERIFIED 19/19 TAMPER_REJECTED 19/19` |
| `f_18(25) <= 57` | 57 | Same code plus one identity column, PR #76 | Same |
| `f_18(26) <= 106` | 106 | [PR #77](https://github.com/borkchop/mod6-weak-or/pull/77), commit `eb2955d` | `VERIFIED 15/15 TAMPER_REJECTED 15/15` |
| `f_18(27) <= 107` | 107 | PR #77 | Same |
| `f_18(28) <= 108` | 108 | PR #77 | Same |
| `f_18(29) <= 109` | 109 | PR #77 | Same |

PR #77 also stores `f_18(24) <= 104` and `f_18(25) <= 105`. Those are verified
and weaker than the PR #76 bounds 56 and 57.

Further verified `f_18` bounds from PR #76 and Wave 16C
([PR #74](https://github.com/borkchop/mod6-weak-or/pull/74), commit `413d6b6`,
`VERIFIED 110/110 TAMPER_REJECTED 220/220`):

| N | best verified upper bound | Source |
|---:|---:|---|
| 18 | 39 | PR #74 |
| 19 | 40 | PR #74 |
| 20 | 41 | PR #74; PR #77 stores length 41 as well |
| 21 | 42 | PR #76, improving the PR #74 length 44 |
| 22 | 45 | PR #74; PR #77 stores length 45 as well |
| 23 | 46 | PR #74 and PR #76 |

### Other verified binary upper bounds from PR #74

| Bound | Source |
|---|---|
| `f_6(6) <= 13`, `f_6(7) <= 14`, `f_6(8) <= 28`, `f_6(9) <= 29`, `f_6(10) <= 61`, `f_6(11) <= 62`, `f_6(12) <= 124` | PR #74 |
| `f_24(24) <= 1018`, `f_24(25) <= 1019`, `f_24(26) <= 2038`, `f_24(27) <= 2039`, `f_24(28) <= 4090`, `f_24(29) <= 4091`, `f_24(30) <= 8182` | PR #74 |
| `f_36(36) <= 475`, `f_36(37) <= 536` | PR #74 |
| `f_36(36) <= 534` | PR #76, verified and weaker than 475 |

PR #74 also verified ternary bounds `g_6(6) <= 40`, `g_6(7) <= 121`,
`g_6(8) <= 364`, and `g_12(12) <= 46`.

## 5. Graded mod-`M` witness

| Claim | Status | Source |
|---|---|---|
| For `M = 12`, a two-block witness on blocks `(15, 4)` gives `N = 19`, with exact degrees `d = 3` and `K = 6`. | `VERIFIED 21/21 TAMPER_REJECTED 21/21` | [PR #73](https://github.com/borkchop/mod6-weak-or/pull/73), commit `b6101e6`, witness id `maxN_M12_L16` in `experiments/wave15a/witnesses.json` |

The same checker also accepts the `N = 5`, `d = 1`, `K = 1` pair and the
benchmark pair `e1+e4` at `N = 14`. Those are verified witnesses. They are
not larger-`N` records for unrestricted mod-6 weak-OR.

## 6. What this scoreboard does not claim

* The asymptotic statements `c -> 1/2` and `c >= 3/10 - o(1)` are written
  arguments plus finite checks. They are not Lean theorems.
* No stored witness closes the gap between the Tardos–Barrington
  `Omega(log N)` lower bound and the Barrington–Beigel–Rudich `O(sqrt N)`
  upper bound for unrestricted mod-6 weak-OR.
* Wave 22A ([PR #86](https://github.com/borkchop/mod6-weak-or/pull/86)) and
  Wave 22B ([PR #87](https://github.com/borkchop/mod6-weak-or/pull/87)) are
  audits of that lower bound. Wave 22B's checker printed `VERIFIED` and
  `TAMPER_REJECTED` in this pass. Neither pull request claims a new degree
  record.
* Remote branches currently stop at Wave 22B. No Wave 21A, Wave 21B, Wave 23,
  or Wave 24 branch was present after fetch.

The executive map of these three problems, including merge order, is in
[`BREAKTHROUGHS_AND_SIEGE_MAP.md`](BREAKTHROUGHS_AND_SIEGE_MAP.md).
