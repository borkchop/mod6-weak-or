# Breakthroughs and siege map

Internal working map for the three open comparisons tracked by the recent
wave branches. Public wording for the same facts is in the README scoreboard.
Every number below is taken from [`RECORDS.md`](RECORDS.md).

`main` is at `08f772a` (merge of PR #40). The Lean development on `main`
already contains the degree-3 symmetric pair at `N = 27` and the two-block
pairs at degrees 6, 7 and 8. The newer matching-vector and code records live
on unmerged branches.

## The three walls

| Wall | Published comparison | What would count as a break |
|---|---|---|
| 1. `Z/6Z` matching-vector constant `c` | Explicit constructions give a positive constant in the normalization `exp(c (log m)^2 / log log m)`. Earlier notes in this repository quote Grolmusz and Kutin constants at most `1/4` for the constructions they analyze. | A verified infinite family with a larger constant, preferably with a written proof and then a Lean proof. |
| 2. Barrington–Beigel–Rudich upper bound | Unrestricted mod-6 weak-OR degree is `O(sqrt N)` (1994). | A verified representation, or a uniform construction, whose degree grows strictly slower than `sqrt N`. Finite `N` records do not by themselves change the exponent. |
| 3. Tardos–Barrington lower bound | Unrestricted mod-6 weak-OR degree is `Omega(log N)` (1998). | A verified argument that every mod-6 weak-OR representation needs degree `omega(log N)`, or a finite obstruction that survives passage to a general lower bound. |

## Wall 1 — `Z/6Z` matching-vector constant

### Fallen or cracked

* Finite families now beat the older stored baselines in every checked
  dimension from 5 through 128. Current best verified sizes include
  `m = 5: 59`, `m = 6: 87`, `m = 7: 196`, `m = 8: 238`, `m = 16: 6,188`,
  `m = 48: 1,732,985`, `m = 64: 8,259,888`, `m = 128: 265,598,656`.
* Restricted records include `S = {1,3,4}` at `m = 6` with size 49, and
  `S = {1,3,4,5}` at `m = 12` with size 299.
* The note on `codex/muse-mv-amplification-breaker` at commit `39a4360`
  gives a written argument that the unrestricted construction reaches
  `c -> 1/2` along a sequence and `c >= 3/10 - o(1)` for every sufficiently
  large dimension. The short-row length is `W+1 = 2^a (2*3^j + 1)`.
* Ten finite instances of that outer construction passed
  `BBR VERIFIED 10/10` and `TAMPER_REJECTED 10/10`.

### Lean-verified

Nothing on wall 1 is Lean-verified. The matching-vector records are
computational certificates.

### Still open

* Lean formalization of the asymptotic argument.
* A separate Claude artifact for the lift `W+1 = 2^a(2*3^j+1)`. The formula
  is present as the short-row choice in the muse note. No Claude branch with
  that formula was found.
* An upper bound on the matching-vector constant, and any family with a
  verified constant larger than `1/2`.
* Wave 20C ([PR #83](https://github.com/borkchop/mod6-weak-or/pull/83))
  correctly recorded that its own Johnson families did not break the
  asymptotic record. That negative verdict is superseded as a description of
  the later muse construction, and the Wave 20C families remain verified
  finite witnesses.

### Branches and PRs

| Item | Role |
|---|---|
| [PR #69](https://github.com/borkchop/mod6-weak-or/pull/69) `wave15b` | Baseline square-orbit families, dimensions 6..14. Needed by PR #85. |
| [PR #75](https://github.com/borkchop/mod6-weak-or/pull/75) `wave18a` | Earlier verified amplifiers, including the size-35 restricted seed. |
| [PR #80](https://github.com/borkchop/mod6-weak-or/pull/80) `wave19a` | Verified families through dimension 16, including size 4,368 at dimension 16. |
| [PR #81](https://github.com/borkchop/mod6-weak-or/pull/81) `wave20a` | Verified families later superseded in most dimensions. |
| [PR #82](https://github.com/borkchop/mod6-weak-or/pull/82) `wave19b` | Verified overlap families above one finite Grolmusz–Kutin curve. Polynomial size. |
| [PR #83](https://github.com/borkchop/mod6-weak-or/pull/83) `wave20c` | Rank-reduced Johnson families; no asymptotic break in that run. |
| [PR #85](https://github.com/borkchop/mod6-weak-or/pull/85) `wave21c` | CRT compression, current best verified sizes for `m = 8..15`. Base branch is `wave15b`, not `main`. |
| `codex/muse-mv-amplification-breaker` at `39a4360` | Current best verified sizes for `m = 5,6,7` and `m = 16..128`, restricted tables, and the asymptotic note. No pull request is open for this branch. |

## Wall 2 — `O(sqrt N)` mod-6 weak-OR upper bound

### Fallen or cracked

Finite verified pairs, which improve or reconfirm the largest known `N` at
small degree:

| d | best verified N | Status |
|---:|---:|---|
| 3 | 27 | Lean on `main` (`deg3_sym_witness_27`); Wave 21C also checked all `2^27` inputs for a second symmetric pair |
| 4 | 36 | Computational, Wave 18A and Wave 21C |
| 5 | 53 | Computational, Wave 18A and Wave 21C |
| 6 | 66 | Lean two-block pair on `main`; symmetric computational maximum is 62 |
| 7 | 77 | Lean two-block pair on blocks `(6, 71)` |
| 8 | 84 | Lean two-block pair on `main` |

Code-length upper bounds that feed the BBR construction:

* `f_18(24) <= 56` from [PR #76](https://github.com/borkchop/mod6-weak-or/pull/76)
* `f_18(26..29) <= 106..109` from [PR #77](https://github.com/borkchop/mod6-weak-or/pull/77)
* `M = 12` graded witness at `N = 19` from [PR #73](https://github.com/borkchop/mod6-weak-or/pull/73)

These are finite records. Wave 18A and Wave 21C both state that the symmetric
degree still tracks the `sqrt N` scale on the checked range. No stored
construction changes the unrestricted `O(sqrt N)` exponent.

### Lean-verified

* `deg3_sym_witness_27` on `main`, merge `898bda1`.
* `exists_weakORPair_d6_n66`, `exists_weakORPair_d7_n77`,
  `exists_weakORPair_d8_n84` on `main`, commit `28f115a`.

This documentation pass did not re-run `lake build`.

### Currently attacked, and not captured

* [PR #84](https://github.com/borkchop/mod6-weak-or/pull/84): no verified
  `d = 4`, `N = 37` pair and no verified `d = 7`, `N = 78` pair. Checker:
  `VERIFIED 15/15`, `TAMPER_REJECTED 15/15`, `CAPTURES 0`.
* [PR #79](https://github.com/borkchop/mod6-weak-or/pull/79): no algebraic
  `(d, K)` capture above ratio `1.75`.
* [PR #78](https://github.com/borkchop/mod6-weak-or/pull/78): `(d = 4, K = 3)`
  sweep did not beat ratio `1.75`.
* Claude branch `claude/d7-n78-asymmetric-vc`: the stored note reports the
  `N = 78` hunt as unknown under its time cap. That branch is not a verified
  record.

### Still open

A uniform mod-6 weak-OR upper bound asymptotically below `sqrt N`.

## Wall 3 — `Omega(log N)` mod-6 weak-OR lower bound

### Fallen or cracked

The published `Omega(log N)` bound still stands. Finite dual certificates and
exact evaluations of the 1998 recurrence sharpen some constants and kill
structured zero sets. They do not raise the general lower bound.

### Lean-verified

`main` already contains several Lean lower bounds for restricted classes
(linear `q`, quadratic `q`, cubic designs, and related origin-degree
statements). Those theorems do not replace the general Tardos–Barrington
bound, and they do not close the gap to `O(sqrt N)`.

### Currently attacked

* Wave 22A, [PR #86](https://github.com/borkchop/mod6-weak-or/pull/86),
  branch `wave22a/tardos-barrington-crt-rank-obstruction`: CRT rank and dual
  audit. The PR reports that the unrestricted bound is not improved past
  `Omega(log N)`.
* Wave 22B, [PR #87](https://github.com/borkchop/mod6-weak-or/pull/87),
  branch `wave22b/tardos-barrington-fourier-gowers-bound`: Fourier / Gowers
  test. The checker printed `VERIFIED` and `TAMPER_REJECTED` in this pass.
  The PR reports that the bound is not broken.
* No Wave 23 or Wave 24 branch was present on the remote after fetch.
* No Wave 21A or Wave 21B branch was present. The Wave 21 artifact on the
  remote is Wave 21C.

### Still open

A general lower bound stronger than `Omega(log N)`, and a Lean proof of any
such improvement.

## Active lanes, Waves 21–24

| Lane | Remote state | Verified outcome |
|---|---|---|
| Wave 21C | Branch `wave21c/muse-crt-factorization-bbr`, PR #85, commit `c2b6a4a` | Matching-vector sizes for `m = 8..16` as stored on that branch, and weak-OR pairs through degree 7. Best current `m = 16` size is the later muse orbit of size 6,188. |
| Wave 21A / 21B | Not present | — |
| Wave 22A | PR #86 | Audit; no claimed break of `Omega(log N)` |
| Wave 22B | PR #87 | Audit; checker re-run here printed `VERIFIED` and `TAMPER_REJECTED` |
| Wave 23 / 24 | Not present | — |
| Muse amplification | Branch `codex/muse-mv-amplification-breaker`, commit `39a4360`, no PR | Current matching-vector scoreboard and the asymptotic note |
| Claude Lean formalization of the matching-vector constant | Not found | Open |
| Codex Lean formalization of the matching-vector constant | Not found on the muse branch | Open |

## Recommended merge order

Merge only verified wins. Leave no-capture and audit branches unmerged unless
Dan wants the negative notes on `main`.

1. **This documentation PR**, once reviewed. It only adds the scoreboard and
   does not depend on the unmerged wave artifacts being present on `main`.
   The scoreboard cites those artifacts by branch and commit.
2. **[PR #69](https://github.com/borkchop/mod6-weak-or/pull/69)**
   (`wave15b/algebraic-mv-grolmusz-breaker`). PR #85 is based on this branch.
3. **Retarget [PR #85](https://github.com/borkchop/mod6-weak-or/pull/85) to
   `main`**, then merge it. Merging #85 while its base is still `wave15b`
   would not put the Wave 21C files on `main`.
4. **Open a pull request for
   `codex/muse-mv-amplification-breaker` and merge it.** This is the current
   matching-vector record branch, including dimensions 16 through 128 and the
   asymptotic note. It is based on `main` at `08f772a`.
5. **[PR #73](https://github.com/borkchop/mod6-weak-or/pull/73)** — `M = 12`,
   `N = 19`.
6. **[PR #76](https://github.com/borkchop/mod6-weak-or/pull/76)** — includes
   `f_18(24) <= 56`.
7. **[PR #77](https://github.com/borkchop/mod6-weak-or/pull/77)** — includes
   `f_18(26..29) <= 106..109`. Merge after #76 so the weaker `f_18(24)`
   witness on #77 does not get treated as the record.
8. Optional historical verified families, if Dan wants the earlier witnesses
   on `main`: [#74](https://github.com/borkchop/mod6-weak-or/pull/74),
   [#75](https://github.com/borkchop/mod6-weak-or/pull/75),
   [#80](https://github.com/borkchop/mod6-weak-or/pull/80),
   [#81](https://github.com/borkchop/mod6-weak-or/pull/81),
   [#82](https://github.com/borkchop/mod6-weak-or/pull/82).

Do not merge as record wins:

* [#70](https://github.com/borkchop/mod6-weak-or/pull/70),
  [#78](https://github.com/borkchop/mod6-weak-or/pull/78),
  [#79](https://github.com/borkchop/mod6-weak-or/pull/79),
  [#83](https://github.com/borkchop/mod6-weak-or/pull/83),
  [#84](https://github.com/borkchop/mod6-weak-or/pull/84)
  — no new capture, or a negative search report.
* [#71](https://github.com/borkchop/mod6-weak-or/pull/71) — reproduction of
  existing `f_12` ceilings.
* [#86](https://github.com/borkchop/mod6-weak-or/pull/86) and
  [#87](https://github.com/borkchop/mod6-weak-or/pull/87) — lower-bound
  audits. PR #87 edits `README.md`, so if it is merged later it should be
  rebased onto the scoreboard README.

Already on `main`, no further merge needed for the Lean records:

* [PR #20](https://github.com/borkchop/mod6-weak-or/pull/20) — degree 3 at
  `N = 27`
* [PR #28](https://github.com/borkchop/mod6-weak-or/pull/28) — degrees 6, 7, 8
  at `N = 66, 77, 84`
