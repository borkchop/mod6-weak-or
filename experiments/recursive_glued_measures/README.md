# Recursive glued-flat dual measures

Exact `F₃` testbed for recursive dual measures on derivative slices.

```sh
python3 experiments/recursive_glued_measures/n27_gate.py
python3 experiments/recursive_glued_measures/run.py
```

`n27_gate.py` checks the `e₁+e₂+e₃` certificates at `N = 27` and
`N = 28`. `run.py` selects slices by derivative origin degree, combines
measures over `F₃`, and writes `results.tsv`. Every stored dual is
rechecked by `exact.check_certificate`, and tampered witnesses are
rejected.

See [`RecursiveGlued.md`](../../RecursiveGlued.md) for the numerical
gate and the Lean statements.
