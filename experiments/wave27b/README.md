# Wave 27B: nested gadgets and trace forms

Locked report: [`RESULTS.md`](RESULTS.md).

Replay the independent checker:

```sh
g++ -O3 -std=c++17 scripts/verify_wave27b.cpp -o /tmp/verify_wave27b
/tmp/verify_wave27b
```

The checker printed `VERIFIED 2/2`, `TAMPER_REJECTED 3/3`, `BBR_SANITY_OK`, `TR7_N28_ORIGIN_KILL_CONFIRMED`, and `CAPTURES 0`.

The checker recomputes the symmetric BBR seeds and the `13`-bit restriction of `Tr(z^7)` on `F_{2^28}`. It does not re-run the search scans.
