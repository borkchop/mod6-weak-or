# Strike 5: exact degree-2 ceiling

Verdict: **UNKNOWN** for the exact non-symmetric ceiling `N*(2)`.
Certified lower bound: **`N*(2) >= 10`**. The symmetric degree-2 ceiling is **8**.
A general algebraic impossibility proof at `N*(2)+1` is **not** finished.

The joint constraint is the castle form

```
q in F2[x]_{<=d},  b in F3[x]_{<=d},  q(0)=b(0)=0,  Z(q) ∩ Z(b) = {0}.
```

Equivalently, `1 - b^2` is an `F3` origin separator of `Z(q)` of degree at most `2d`.
For `d=2` that separator degree is at most 4, so origin degree `>= 5` kills every quadratic partner.

## Symmetric ceilings

`symmetric.py` enumerates every pair of elementary-symmetric polynomials of degree at most `d`.

| d | symmetric ceiling | last surviving pair |
|---|---:|---|
| 1 | 5 | `q = e1`, `b = e1` |
| 2 | 8 | `q = e2`, `b = e1` or `b = e1 - e2` |
| 3 | 27 | `q = e1+e2+e3`, `b = 2 e2 + e3` or `b = e2 + 2 e3` |
| 4 | 36 | recorded by the same enumerator |

No symmetric degree-2 pair survives at `N=9`. The user example `q=e2`, `b=e1-e2` is one of the four `N=8` pairs.

## Non-symmetric degree 1

`d1_exact.cpp` enumerates every linear `q` and every linear `b`.

| N | q with a partner | pairs |
|---|---:|---:|
| 1 | 2 | 5 |
| 2 | 4 | 20 |
| 3 | 7 | 44 |
| 4 | 5 | 10 |
| 5 | 1 | 2 |
| 6 | 0 | 0 |
| 7 | 0 | 0 |

**`N*(1) = 5`**, not 3. The unique `N=5` survivor is parity: `q = e1`, `b = e1`.
Witness: [`witness_N5_d1.json`](witness_N5_d1.json). Independent check and tamper rejection: `verify.py`.

## Non-symmetric degree 2

Symmetric search stops at 8, but a non-symmetric ternary partner of `q = e2` exists at `N=9` and `N=10`.

| N | `q = e2` partner | origin degree of `Z(e2)` | status |
|---|---|---:|---|
| 8 | SAT, also the symmetric pair | 2 | witness |
| 9 | SAT, independently verified | 3 | witness, beats symmetric 8 |
| 10 | SAT and the stored pair [`witness_N10_e2.json`](witness_N10_e2.json) | 4 | witness |
| 11 | dual certificate, origin degree 5 | 5 | **KILL for `q=e2`** |

The `N=10` pair has `q = e2` and a non-symmetric `b`. `verify.py` reports 0 violations on all 1023 nonzero inputs. Tamper checks reject the zero polynomial, an unused extra coordinate, and deletion of the first `b` term.

At `N=11`, [`dual_e2.json`](dual_e2.json) stores weights `g` on `Z(e2)` with `g(0)=1` and every moment of degree `<= 4` equal to 0 mod 3. Support size 380. `check_dual.py` recomputes the 562 moments and rejects tampered copies. Therefore no degree-4 separator exists, so no quadratic `b` partners `e2` at `N=11`.

This dual is a human-checkable obstruction for the single quadratic `e2`. It is not a proof for every quadratic.

## Why the 5-flat argument does not finish `N=11`

Every quadratic on 11 bits vanishes on a linear subspace of dimension at least 5: the polar rank is `2r <= 10`, a maximal isotropic subspace plus the radical has dimension `11-r`, and the zero set of the restricted linear form has dimension at least `10-r >= 5`.

That does **not** force origin degree `>= 5`. Origin degree of a linear subspace can be strictly smaller than its dimension, because ambient `F3` monomials restrict nontrivially. Random 5-flats in `F2^11` had origin degree 2, 3 or 4 in 160 samples, never 5. So the vanishing flat alone cannot prove the `N=11` kill.

## General `N=11` evidence, not a proof

`quad_origin.cpp` and `hill_origin.cpp` compute the exact `F3` origin degree of `Z(q)`.

* `N=10`: `e2` has origin degree 4. Matching has 5. Sixty random quadratics all had origin degree 5. A hillclimb from `e2` stayed at degree 4, so the degree-4 locus at `N=10` is larger than the single form `e2`.
* `N=11`: `e2` has origin degree 5. 110 random quadratics all had origin degree 5 or 6. A 40-step hillclimb from `e2` never dropped below 5.

These samples support `o(Z(q)) >= 5` for every quadratic on 11 bits, which would prove `N*(2) = 10`. They are not an exhaustive classification, and this strike did not extract a general algebraic proof. Direct SAT for unrestricted `N=11` was not completed. Local search did not recover even the known `N=10` partner, so it is not used as evidence of absence.

A previous branch `codex/unrestricted-d2-and-algebraic` claimed an exhaustive `N=11` kill by graph enumeration and DRAT. That pipeline was not replayed here, and it is not treated as a certificate of this strike.

## Composition

A disjoint composition of the `N=10` degree-2 pair would give a degree-4 pair on 20 bits:

```
Q = q(x) + q(y) + q(x)q(y)          over F2
B = b(x)^2 + b(y)^2 - b(x)^2 b(y)^2  over F3
```

The full `2^20` check did not finish inside the wall-clock cap, so composition is **UNKNOWN**. Even a successful check would give `N=20` at degree 4, which sits on the BBR `O(sqrt(N))` scale and does not close the 28-year gap.

## Scaling of the separator mechanism

The implication

```
o_{F3}(Z(q)) > 2d    =>    no degree-d partner b
```

is general: `1-b^2` has degree at most `2d`. It already kills `e2` at `(d,N)=(2,11)`. It does not by itself give a uniform lower bound `o >= 2d+1` for cubics or quartics. Random 5-flats show that the quadratic vanishing-subspace dimension is strictly weaker than origin degree, so the same flat count cannot be reused as a degree-3 or degree-4 impossibility proof.

## Replay

```sh
cd experiments/strike5_d2_ceiling
python3 -B symmetric.py
g++ -O3 -std=c++17 d1_exact.cpp -o d1_exact && ./d1_exact
python3 -B verify.py witness_N8_symmetric.json --n 8 --d 2 --tamper
python3 -B verify.py witness_N5_d1.json --n 5 --d 1 --tamper
python3 -B verify.py witness_N10_e2.json --n 10 --d 2 --tamper
python3 -B verify.py sat_runs/witness_N9_e2.json --n 9 --d 2 --tamper
python3 -B check_dual.py dual_e2.json --N 11 --K 4 --tamper
python3 -B sat_d2.py --N 9 --mode e2 --out sat_runs --timeout 60
g++ -O3 -std=c++17 quad_origin.cpp -o quad_origin && ./quad_origin 11 40 1
```

Each Python script arms `alarm(180)`. SAT CNF files are regenerated and are not stored.

## Verdict line

**UNKNOWN.** Non-symmetric degree 2 reaches at least `N=10`, two above the symmetric ceiling 8. `q=e2` is impossible at `N=11` by an explicit dual. The exact value of `N*(2)` and a general algebraic proof at the next integer remain open in this strike.
