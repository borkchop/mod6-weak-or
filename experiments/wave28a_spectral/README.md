# Wave 28A: Huang-style signed adjacency on `Z(q)`

## Verdict

The spectral / sensitivity / Huang signed-adjacency attack does **not**
prove `deg = ω(log N)` for unrestricted mod-6 weak-OR pairs, and it does
**not** beat the Wave 24F ceiling `N ≤ d(2^{d+1}+1)`.

The Tardos–Barrington lower bound remains `Ω(log N)`. No Lean theorem is
added.

## Operators tested

Huang's signed adjacency `A` of the `N`-cube satisfies `A² = N I`. Three
operators indexed by the binary zero set `Z(q)` were built from that
signing.

1. **Induced principal submatrix** `A_Z = A[Z,Z]`. This is the direct
   Huang restriction.
2. **Distance-2 signed adjacency** on `Z`, with the sign of the two-step
   path that flips the lower bit first.
3. **Bipartite Gram** `G = B Bᵀ`, where `B = A[Z, Zᶜ]`.

Cauchy interlacing puts every eigenvalue of `A_Z` in `[-√N, √N]`.

## Exact obstruction

The Boolean cube is bipartite by Hamming parity. Every tested BBR /
parity / `e₁+e₂+e₃` zero set lies in the even-weight side, so:

* the induced 1-skeleton on `Z(q)` is empty;
* `A_Z` is the zero matrix, independently of the ternary partner `F`;
* the bipartite Gram equals `N I`, again independently of `F`.

Huang's lemma is also silent on these witnesses: `|Z(q)| ≤ 2^{N-1}`.

A quantity that vanishes, or equals `N I`, on an infinite family of
valid pairs cannot force `deg F = ω(log N)`.

The mixed-parity PR #90 quadratic at `N=10` is the exception that makes
`A_Z` nonzero. There `|Z|=496 ≤ 512`, `λ_max(A_Z)≈2.828 ≤ √10`,
`rank_{F₃}(A_Z)=400`, and the origin degree is `4`. The same numbers
occur for the matching quadratic. Interlacing still caps the spectrum
by `√N`, and `|Z|` stays below the Huang threshold.

The distance-2 substitute is nonzero on BBR zero sets, but its rank is
essentially `|Z|` (`|Z|-1` at BBR `N=10`). Rank therefore does not
encode the pair degree.

## Witness table

| witness | `N` | `deg` | `|Z|` | origin deg | induced `A_Z` | Huang `|Z|>2^{N-1}` |
|---|---:|---:|---:|---:|---|---|
| parity `(e₁,e₁)` | 5 | 1 | 16 | 2 | zero | no |
| PR #90 quadratic | 10 | 2 | 496 | 4 | `λ_max≈2.828`, `F₃`-rank 400 | no |
| matching quadratic | 10 | 2 | 496 | 4 | same induced ranks as PR #90 | no |
| BBR mod `(4,3)` | 10 | 3 | 256 | 2 | zero | no |
| BBR mod `(8,3)` | 12 | 7 | 496 | 1 | zero | no |
| `e₁+e₂+e₃` | 12 | 3 | 992 | 3 | zero | no |
| BBR mod `(4,9)` | 27 | 8 | `2^{25}` | — | empty 1-skeleton | no |
| `q=e₁+e₂+e₃`, `F=e₂+2e₃` | 27 | 3 | `2^{25}` | — | empty 1-skeleton | no |

BBR sanity: a claimed uniform lower bound `deg ≥ ⌈N/4⌉` is already false
at `N=27`, where a degree-3 pair exists. The Wave 24F ceiling holds on
every row.

## Replay

```
gcc -O2 -std=c11 -o /tmp/wave28a_verify experiments/wave28a_spectral/verify.c
/tmp/wave28a_verify
python3 experiments/wave28a_spectral/verify_independent.py
```

The C verifier prints `ALL_VERIFIED`, `BBR_SANITY_OK`, and
`TAMPER_REJECTED`. The independent Python checker recomputes the
witnesses, origin degrees, operators, and spectra from scratch.

## Not claimed

No `ω(log N)` lower bound. No new universal ceiling below
`d(2^{d+1}+1)`. No new `N_max` record.
