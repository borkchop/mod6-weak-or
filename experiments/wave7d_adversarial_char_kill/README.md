# Wave 7D — Adversarial kill search against the Wave 6B character family

**CHARACTER FAMILY SURVIVES TO N=27**

No counterexample was found. Every finished Wave 6C killer with `o(Z(q)) > K` was certified by at least one character in `A_6B = {0, e_0, ..., e_{N-1}, 63, alternating, all-ones}` or, when that scan stopped at the first success, by the unweighted Gram. Hill-climbing degree-3 cubics at `N = 14, 16` raised the `A_6B` fail count but never emptied the family. On the BBR wall `e1+e2+e3` at `N = 27`, the weight-1 character `e_0` certifies `o > 5`, and the symmetric origin degree is `6`.

No Lean file was added. No pull request.

## What was tested

The weighted Gram is the Wave 6B matrix

```
G^{(alpha)}_{S,T} = sum_{x in Z'(q)} (-1)^{<alpha,x>} x^{S union T}  (mod 3).
```

A solution of `G^{(alpha)} c = e_empty` produces the dual `mu(x) = (-1)^{<alpha,x>} Q_c(x)` and proves `o > K`.

Hard instances not finished by Wave 6B:

| instance | N | K | result |
|---|---|---|---|
| bent+cubic | 14,16,18 | 3,4,5 | certified |
| e2 | 14,16,18 | 3,4,5 | certified |
| Dickson | 14 | 3,4,5,6 | certified |
| low-rank r=1,2 | 14,16 | 3,4,5 | certified |
| block_bbr | 16,18 | 3,4,5 | certified |
| lowcube | 16 | 3,4,5 | certified |

The sharpest fully scanned row is Dickson at `N = 14`, `K = 3`: `16/18` characters in `A_6B` fail, and the alternating character rescues the certificate. bent+cubic at the same cell fails `12/18` and is rescued by the all-ones character.

Adversarial hill-climbing of degree-3 `q` kept `o > K` and maximised `A_6B` failures. The worst climbed cubic is the `N = 14`, `K = 3` bent start, still `12/18` failures, rescued by all-ones. No climbed instance broke `A_6B` or the weight-2 extension.

## `e1+e2+e3` through the BBR wall

A character of weight `w` is invariant under `S_w x S_{N-w}`. The compressed Gram on orbit types is tiny, and a successful compressed solve is a sound dual. Compressed failure is not a kill: over `F_3` one cannot average a non-invariant solution when `3` divides the group order.

Symmetric origin degrees, matching the BBR wall and the `N = 28` crossing:

| N | o_sym | K tested | winning weight w | A_6B weight among compressed winners |
|---:|---:|---|---:|---|
| 20 | 5 | 4 | 3 | none; K=5 has o <= 5 |
| 23 | 5 | 4 | 6 | 6 (`alpha = 63`) |
| 24 | 6 | 4,5 | 7 | none among compressed A_6B weights |
| 27 | 6 | 4,5 | 1 | 1 (`e_0`) |
| 28 | 7 | 5,6 | 2 | none; weight-2 certifies the crossing |

The winning weight is `3, 6, 7, 1, 2` at `N = 20, 23, 24, 27, 28`. It does not grow monotonically with `N`. At the wall `N = 27`, `A_6B` itself supplies the certificate.

Wave 6B already recorded an unweighted full-Gram pivot for `e1+e2+e3` at `N = 20`, `K = 4`. The compressed `w = 0` solve misses that dual, which is the `F_3` averaging obstruction, not a family failure.

## Gates and verifier

```
VERIFIED 369/369
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
```

The verifier rebuilds the reference cubics, recomputes every stored dual from `mu(x) = (-1)^{<alpha,x>} Q_c(x)`, rejects tampered coefficients, checks the degree-5 separator of `e1+e2+e3` at `N = 23`, and checks the `b = sum x_i` origin-degree gate.

## Replay

```sh
python3 -B experiments/wave7d_adversarial_char_kill/run_stress.py
python3 -B experiments/wave7d_adversarial_char_kill/run_e123.py
python3 -B experiments/wave7d_adversarial_char_kill/run_hill.py
python3 -B experiments/wave7d_adversarial_char_kill/verify.py
```

Each script is capped at 180 seconds.

## What this does not prove

* Survival through `N = 27` is a finite certificate pattern, not an `omega(log N)` theorem.
* At `N = 24`, the stored certificate uses weight `7`. A full `A_6B` Gram scan at that cell was stopped at wrap-up; compressed `A_6B` failure there is not a kill.
* At `N = 28`, the stored certificate uses weight `2`. Compressed `A_6B` weights did not produce an invariant dual; the full `A_6B` Gram at `N = 28` was not built.
