# Wave 39A: higher-modulus projections to Z/6Z

A matching-vector family in dimension `m` is a list of pairs `(u_i, v_i)` in
`(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for
`i ≠ j`.

This directory builds Barrington–Beigel–Rudich covering polynomials and
Grolmusz linearizations over `Z/12Z`, `Z/18Z` and `Z/30Z`, and finite-field
seeds over `F_4` and `F_9`. Each family is pushed through reduction,
unit multiples, digit expansion, affine recombination, trace and basis maps,
and the resulting `Z/6Z` inner products are checked directly.

The covering tables use Python integers. The C++ family builders only evaluate
weights at most 8, where the binomial sums fit in 64 bits.

## Replay

```bash
bash experiments/wave39a/run_all.sh
```

The verifier prints `VERIFIED`, `TAMPER_REJECTED` and `NO_CAPTURE` when the
projections do not beat `c = 1/2` and do not smash the standing finite records.

Do not merge unless separately requested.
