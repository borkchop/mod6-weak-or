# Wave 24D: finite Z/6Z matching-vector records for m = 5..16

A family of size `M` in dimension `m` is a list of pairs `(u_i, v_i)` in
`(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for
`i ≠ j`.

The standalone checker is `python3 scripts/verify_wave24d.py`. It reloads
every stored family, recomputes all `M^2` inner products from the raw
vectors, reconstructs each orbit family from its patterns, and rejects a
one-coordinate tamper of each witness.

## Verified records

| m | previous M | verified M | construction |
|---:|---:|---:|---|
| 6 | 87 | **116** | translated orbits of size 112, then four compatible insertions |
| 8 | 238 | **266** | translated coordinate orbits |
| 9 | 378 | **387** | translated coordinate orbits |
| 10 | 570 | **605** | translated coordinate orbits |
| 11 | 825 | **957** | translated coordinate orbits |
| 12 | 1155 | **1211** | translated coordinate orbits |
| 13 | 1573 | **2158** | translated coordinate orbits |
| 14 | 2093 | **3185** | translated coordinate orbits |
| 15 | 2730 | **4383** | translated coordinate orbits |
| 16 | 4368 | **6188** | weight-5 orbit on background `(0,5)` plus weight-4 orbit on background `(5,5)` |

The dimension-5 size `59`, the symmetric dimension-6 size `80`, and the
dimension-7 size `196` were not improved in this run. The stored `m = 5`
family of size `59` admits no extra isotropic pair.

## Orbit patterns

A pattern `[a, b, [x1,y1], ...]` is the background pair `(a,b)` together
with nonzero marks placed on distinct coordinates. Compatibility of two
patterns depends on `m mod 6`. The captured unions are:

| m | patterns |
|---:|---|
| 8 | `[0,3,[1,1],[1,1],[5,5]]`, `[2,3,[1,1]×4]`, `[2,2,[1,1],[1,1]]` |
| 9 | `[0,3,[1,1],[1,1],[5,5]]`, `[2,3,[1,1]×4]`, `[1,1,[3,3]]` |
| 10 | `[0,5,[1,1],[1,1],[3,3]]`, `[2,2,[1,1],[3,3]]`, `[3,2,[1,1],[4,4]]`, `[1,3,[2,2],[2,2]]`, `[2,5,[1,1]]`, `[5,2,[1,1]]` |
| 11 | `[0,3,[1,1],[1,1],[5,5]]`, `[3,2,[1,1]×5]` |
| 12 | `[0,5,[1,1]×5]`, `[2,5,[1,1]×3]`, `[3,2,[1,1],[4,4]]`, `[1,5,[1,2],[1,2]]`, `[1,1]` |
| 13 | `[0,5,[1,1]×5]`, `[1,4,[1,1],[1,1],[5,5]]`, `[2,1,[1,3]]` |
| 14 | `[2,5,[1,1]×5]`, `[3,0,[1,1],[1,1],[5,5]]`, `[3,1,[1,2],[1,2]]` |
| 15 | `[0,5,[1,1]×5]`, `[5,4,[1,1],[1,1],[5,5]]`, `[1,1,[3,3]]` |
| 16 | `[0,5,[1,1]×5]`, `[5,5,[1,1]×4]` |

The `m = 16` family has size `C(16,5) + C(16,4) = 4368 + 1820 = 6188`.
For a 5-set `S` the left vector is the indicator of `S` and the right
vector is `5` off `S`. For a 4-set `W` both vectors equal `5` off `W`.
The inner-product formulae are recorded in Lean.

## Lean

`Mod6WeakOR/MatchingVectorsZ6.lean` proves:

* `exists_mv_m6_M116`
* `exists_mv_m16_M6188`

The dimension-6 table is checked by `decide`. The dimension-16 family is
proved from the orbit inner-product identities. The file uses neither
`sorry` nor `native_decide`.

## Replay

```bash
python3 scripts/wave24d_build.py
python3 scripts/verify_wave24d.py
```

Do not merge unless separately requested.
