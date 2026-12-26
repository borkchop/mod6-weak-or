# Lane D: subspace-locked `k = 11..14` LNS for `<4,4,4>` over GF(2)

Search for a rank `<= 46` bilinear scheme beating the AlphaTensor / Kauers–Moosbauer rank-47 record.

This lane does **not** repeat free-mode `k = 6..10` deletions. It deletes `k ∈ {11,12,13,14}` terms, compresses the residual to its flattening core, and asks whether that core has rank `<= k-1`.

## Reproduce

```bash
cd experiments/mm444_bork_d
python3 -m pip install python-sat pycryptosat
make
python3 build_pool.py
python3 isotropy_seeds.py
./lns_engine --pool seeds/pool_rank47.txt --out . --mode all
./koszul_bound cores/mined_cores.jsonl logs/koszul_bounds.jsonl
python3 decide_open.py
python3 verify_gf2_444.py certificates/alphatensor_r47.json
```

`verify_gf2_444.py` checks all 4096 Brent equations and 10,000 random GF(2) matrix products.

## Method

1. Load and independently verify the rank-47 pool from PRs #226, #227, and #228.
2. The stored rank-47 schemes are flip-free, so extra presentations come from `GL(4,2)^3` sandwiches and from rank-48 reductions.
3. Exhaustive 2-term and 3-term deletion repairs.
4. Mine subsets whose residual has small mode-flattening rank, compress to the `(r_U, r_V, r_W)` core, and certify conciseness by reconstruction.
5. Koszul flattenings give an exact lower bound. If that bound is `>= k`, the `k` terms cannot be replaced by `k-1` terms.
6. Remaining cores are attacked by CryptoMiniSat XOR-SAT, mode-fixed U-library SAT, and GF(2) local search.

See `RESULTS.md` for the measured outcome.
