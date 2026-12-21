# Wave 26B: unrestricted non-symmetric weak-OR search

Verdict: **NO CAPTURE**. No verified pair at `d = 3`, `N >= 28` or
`d = 4`, `N >= 37`. The `d = 3` record remains `N = 27` and the
`d = 4` record remains `N = 36`. No Lean file was added.

The 18-minute wall-clock cap expired during engine construction and
calibration. The unrestricted / cyclic / dihedral / palindromic
campaign at the open lengths did not start. This note locks only the
completed calibration results.

## What was built

* `search.cpp`: cyclic, dihedral, palindromic and unrestricted
  coefficient models; simulated annealing; WalkSAT; Kissat CEGAR;
  structured seeds (symmetric, palindromic, consecutive windows,
  quadratic-residue circulants).
* `verify.cpp`: independent zeta evaluation on the full cube for
  `N <= 28`, and a complete weight enumeration when a larger witness
  is fully symmetric.
* `verify_all.py`: tamper-checked replay of every locked witness.

Kissat 4.0.5 was compiled outside the repository and is not committed.

## Calibration locked here

| instance | result | check |
|---|---|---|
| palindromic `d = 2`, `N = 10` | SAT | full cube, tamper rejected |
| cyclic / dihedral `d = 2`, `N = 8, 10` | SAT | full cube, tamper rejected |
| cyclic `d = 2`, `N = 11` | UNSAT | Kissat |
| symmetric `d = 3`, `N = 27` | SAT | full cube, tamper rejected |
| cyclic / dihedral `d = 3`, `N = 27` | SAT, same symmetric pair | full cube |
| symmetric `d = 3`, `N = 28` | 1 violation | engine self-test |
| symmetric `d = 4`, `N = 36` | SAT | weight enumeration, tamper rejected |
| symmetric `d = 4`, `N = 37` | 1 violation | engine self-test |

CEGAR recovered the known `d = 2` cyclic pairs and proved cyclic
`d = 2`, `N = 11` UNSAT. Pinned SAT encoding of the known `d = 3`,
`N = 27` cyclic and dihedral pairs is satisfiable. Unpinned CEGAR at
that length timed out and is **not** an UNSAT claim.

## Not searched in this wave

The open targets `d = 3`, `N = 28..32` and `d = 4`, `N = 37..42`
were not entered. In particular this wave does not decide
`Z_28`, `D_28`, palindromic, or unrestricted pairs at `N = 28`,
and it does not decide `Z_37` or `D_37` at `N = 37`.

## Replay

```
cd experiments/wave26b
make
python3 -B verify_all.py
```

Expected tail:

```
VERIFIED 10/10
TAMPER_REJECTED 10/10
BBR_SANITY_OK
B_SUM_GATE_OK
CAPTURES 0
```
