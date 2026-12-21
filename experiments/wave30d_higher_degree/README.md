# Wave 30D: higher-degree perturbation and multi-block search

Verdict: `NO_CAPTURE`.

No pair was found past the standing finite ceilings

* degree 5, `N = 53`;
* degree 6, `N = 66`;
* degree 7, `N = 77`.

A pair is a multilinear polynomial `q` over `F_2` and a multilinear
polynomial `F` over `F_3`, both of degree at most `d` and both vanishing
at the origin, such that every nonempty Boolean input is a non-zero of
`q` or of `F`.

## Standing witnesses

* Degree 5 uses the symmetric pair on 53 points:
  `q = e_1+e_2+e_3+e_4+e_5` and `F = e_1+e_3+2e_4+e_5`.
* Degree 6 uses the two-block record on blocks `(4, 62)` from
  `Mod6WeakOR/TwoBlockRecords.lean`.
* Degree 7 uses the two-block record on blocks `(6, 71)` from the same
  file.

The independent verifier rebuilds every evaluation from binomial
products and reports

```
VERIFIED 3/3
TAMPER_REJECTED
BBR_SANITY_OK
NO_CAPTURE
```

## Perturbations of the standing witnesses

`perturb_search.cpp` adds 1 to 4 extra variables to each standing
witness. The original swap blocks stay symmetric. The extra variables
are treated individually, and every cross monomial of degree at most
`d` is allowed. The engine is an OpenMP tabu/memetic search followed by
CaDiCaL/Kissat CEGAR.

CaDiCaL proved the following extra-variable families unsatisfiable:

* degree 5, original block 53, plus 1, 2, 3 or 4 free bits
  (`N = 54, 55, 56, 57`);
* the same search at degrees 6 and 7 reached orbit `bad` values
  `1, 3, 7, 15` and did not find a pair with `bad = 0`.

A later Kissat run also proved the one-bit extensions of the standing
two-block records unsatisfiable:

* degree 6, blocks `(1, 4, 62)`, `N = 67`;
* degree 7, blocks `(1, 6, 71)`, `N = 78`.

## Multi-block SAT

Kissat and CaDiCaL were used on swap-block partitions.

* Degree 5, `N = 54`: every two-block split `(a, 54-a)` with
  `1 <= a <= 27` is unsatisfiable.
* Degree 5, `N = 54`: every three-block split with a block of size 1
  that finished in the follow-up pass is unsatisfiable, as are
  `(1,1,53)`, `(18,18,18)` and `(4,25,25)`.
* Degree 5, `N = 54`: several four-block splits with a block of size 1
  are unsatisfiable. Larger four-block splits and many three-block
  splits with minimum block at least 2 timed out.
* Degree 6, `N = 67`: the three-block and four-block scan did not
  finish inside the time cap, apart from the one-bit extension
  `(1, 4, 62)` above.

These are computational exclusions of structured families. They are
not a proof that no unrestricted pair exists at the target sizes.

## Replay

```
bash experiments/wave30d_higher_degree/run.sh
python3 experiments/wave30d_higher_degree/standalone_verify.py
```

Each script is capped at 180 seconds. The campaign as a whole is
capped at 18 minutes. Tables are in `results.tsv`,
`perturb_results.tsv`, `sat_results.tsv`, `followup_results.tsv`,
`dedicated_results.tsv` and `sample_results.tsv`.
