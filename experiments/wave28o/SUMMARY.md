# Wave 28O — sparse Newton / CEGAR attack on the BBR cliff

Status: computational search, stopped at the 18-minute wall-clock cap.
**No `d = 3`, `N ≥ 28` witness and no `d = 4`, `N ≥ 37` witness was captured.**
The 32-year Barrington–Beigel–Rudich records at these degrees therefore stand:
the best verified pairs remain the symmetric seeds at `d = 3`, `N = 27` and
`d = 4`, `N = 36`.

A pair `(q, F)` is valid when `q` over `F_2` and `F` over `F_3` both have
degree at most `d`, both vanish at the origin, and no nonzero Boolean point
is a common zero. `bad` is the number of such common zeros.

## Calibration (exact, tamper-checked)

Independent verifier: [`verify.cpp`](verify.cpp) (SOS zeta, high bit first).
Python cross-check: [`verify.py`](verify.py) (numpy zeta) at `N = 27`.

| seed | `N` | `d` | full-cube bad | verifier |
|---|---:|---:|---:|---|
| `q = e1+e2+e3`, `F = 2 e2 + e3` | 27 | 3 | 0 / 134217727 | `VERIFIED`, `TAMPER_REJECTED`, `BBR_SANITY_OK`, `B_SUM_GATE_OK` |
| same pair | 28 | 3 | 1 (the full set) | `FAIL` |
| `q = e1+e2+e3+e4`, `F = 2 e2 + e3 + e4` | 20 | 4 | 0 / 1048575 | `VERIFIED`, `TAMPER_REJECTED` |
| same pair | 36 | 4 | 0 / 68719476735 | `VERIFIED`, `TAMPER_REJECTED`, `BBR_SANITY_OK`, `B_SUM_GATE_OK` |
| same pair | 37 | 4 | 1 (the full set) | `FAIL` |

## Searches completed before the cap

Every completed run ended `NOT_FOUND`. Exact bad counts are full-cube.

| lane | exact bad | note |
|---|---:|---|
| `d = 3`, `N = 28`, one-bit extension of the `N = 27` seed | 22313390 | 69392 annealing steps; sample score stalled at 3226 |
| `d = 3`, `N = 28`, cyclic-window Newton support | 44740491 | window 7 |
| `d = 3`, `N = 28`, circulant, diameter ≤ 8 | 44755066 | |
| `d = 3`, `N = 28`, sparse restarts | 44730283 | 4 restarts |
| `d = 3`, `N = 28`, CEGAR repair of an extension `F` | — | killed at the cap after 6 rounds, each with ~1900–2500 `F_2` drops |
| `d = 4`, `N = 37`, one-bit extension | — | first attempt produced no completed candidate before timeout |

Near-miss files in [`runs/`](runs/) are **not** witnesses: each still has
millions of common zeros.

## Verdict

The sparse-monomial / small-Newton-polytope local search plus CEGAR repair
did not break the BBR cliff. No Lean formalization was written, because
there is no new pair to certify.
