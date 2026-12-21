# Wave 38B: coupled communication invariants and the base-2 ceiling

The Tardos–Barrington lower bound says that a mod-6 weak-OR pair of
degree `d` needs `d = Ω(log N)`. The current universal ceiling is the
flat-weight bound, whose leading term is `(4/3) d 2^d`. The exponential
base is still `2`.

This note records a coupled communication audit. After a partition of
the variables, `q` and `P = 1-F^2` become matrices over `F2` and `F3`.
Weak-OR is the condition that `P` vanishes on every nonzero zero of `q`.
The invariants tested are joint fooling sets, rectangle discrepancy,
`Z/6Z` rank, and the rank of `q` restricted to the vanishing locus of
`P`.

Every invariant stays below `N` on the recorded witnesses, including the
degree-2 pair at `N = 10` and the symmetric pairs at `N = 27` and
`N = 36`. Those witnesses are compatible with the three Muse gates, and
random cubics and quartics at `N ≤ 10` still have degree-`2d`
separators. The audit therefore does not prove `N ≤ C · α^d` for any
`α < 2`, and it does not prove `d = ω(log N)`.

The `q`-alone overlap route is excluded separately. Two random
quadratics with the same number of zeros can differ on whether a
degree-`4` separator exists, so a zero-set statistic of `q` does not
see the coupling through `P`.

Replay and the exact tables are in
[`experiments/wave38b_coupled_comm/README.md`](../experiments/wave38b_coupled_comm/README.md).
