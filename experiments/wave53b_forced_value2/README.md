# Wave 53B: Boolean F₃ separators

Exact scans for Boolean separators of binary zero sets. A Boolean separator is a degree-`K` polynomial over `F₃` that equals 1 at the origin, vanishes on the nonzero zeros, and takes only the values 0 and 1 on the Boolean cube.

```sh
python3 experiments/wave53b_forced_value2/run_wave53b.py
python3 scripts/verify_wave53b.py
```

`sep.c` decides linear separators and, when the affine space is small enough, Boolean separators. `symbool.c` exhausts symmetric Boolean separators. `sympartner.c` exhausts symmetric ternary partners of degree `2d`; those partners need not give a Boolean separator of degree `2d`, because `1 - F²` can have degree up to `4d`.

The report is `docs/WAVE53B_FORCED_VALUE2.md`.
