# Wave 38C multivariate covering search

The covering condition and the constant `lambda` are defined in
[`docs/wave38c_multivariate_covering.md`](../../docs/wave38c_multivariate_covering.md).

```bash
python3 experiments/wave38c/run_wave38c.py
python3 scripts/verify_wave38c.py
```

`cover_search` writes `best_r2.json`, `best_r3.json`, `best_r4.json`, and
`best.json`. `ring_search` checks the first-order model on `(Z/6Z)^r`.
Each compiled search is capped at 170 seconds, and the runner enforces a
180-second cap per command and a 15-minute total cap.

The verifier does not call the search programs. On the stored witnesses it
prints `VERIFIED`, `TAMPER_REJECTED`, `BEST_LAMBDA 1.401530`, and
`LAMBDA_GT_2 no`.
