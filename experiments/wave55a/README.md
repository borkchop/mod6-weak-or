# Wave 55A: labeled asymmetric Grolmusz

```bash
python3 experiments/wave55a/run_wave55a.py
python3 scripts/verify_wave55a.py
```

The runner writes `data/wave55a/summary.json` and two small witnesses.
The verifier reloads those witnesses, recomputes every inner product
modulo 6, and rejects a one-coordinate tamper.
