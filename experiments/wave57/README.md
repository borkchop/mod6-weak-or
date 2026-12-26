# Wave 57: strong products of quadratic Cayley graphs

This directory screens the graphs

```
H(Q) = G_2(Q_2) ⊠ G_3(Q_3)
```

attached to upper-triangular quadratic forms on `(Z/6Z)^r`.

Replay:

```bash
python3 experiments/wave57/run_wave57.py
python3 scripts/verify_wave57.py
```

The driver classifies quadratic zero sets up to `GL(r, F_p)`, computes
independence numbers, clique numbers, and Lovász theta, and stores the
resulting tables under `data/wave57/`. The verifier is independent of the
search driver.
