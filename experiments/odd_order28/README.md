# Odd-order cubic sweep on 28 sites

All 12 actions within the cap were UNSAT in round one. No model reached
the full-cube verifier. The 7+21 order-21 action and the two order-27
actions exceeded 100 nonconstant coefficients per field. The order-1323
action imposes **more** symmetry than the order-21 one. Its result does
not exclude the latter.

`results.tsv` gives CaDiCaL wall seconds for the successful proof runs,
excluding seed generation and proof replay. The plain Frobenius run hit
its five-minute limit. The interpolated version of the same action
finished within that window. The midpoint extension used additional
ordinary subset rows after an initial run with the default seed.
Forced counts refer to nonempty subset orbits before profile deduplication.

## What the exclusions cover

For any odd-order group G preserving F, an arbitrary binary partner q
would give an invariant partner by summing q(gx) over G in F2. Every
nonzero zero of F has value one in every summand. Degree and normalization
are preserved. Thus these exclusions require symmetry **only of F**.

In fact, invariance of F under the 27 translations of the additive
group of GF(27) already suffices for impossibility. See
`../parallel_lines28.py` for the argument and finite checks. The unions of
parallel lines give a binary system of rank 131 on 131 coefficients.
The fixed-bit extension leaves two quadratic possibilities, both ruled
out by ternary interpolation. This also handles the translation action
with 146 coefficients without a SAT search above the cap.

## Proof inputs

* Each action has only odd monomial orbits and no nonidentity involution.
  The C++ prefilter checks every nonempty subset orbit. Wherever the
  binary evaluation form vanishes identically, the weight is divisible
  by four (use degrees one and two) and below 28 (use oddness).
  The ternary cubic e3-e2 is nonzero on all six possible weights.
* Seven proofs use only subset constraints and sign normalization.
  Four use the 27-site restriction F = c(e3-e2), derived in
  `../parallel_lines28.py` after the forced binary rows fix q on those
  sites. The fixed-bit extension stays free. For C27:C3, `../cyclic28.py`
  derives binary equations of rank 44 from 119 families of ternary
  residue classes. LRAT certifies the generated CNFs. The derivation of
  the additional equations is separate from LRAT.

## Small cores

The three smallest subset-only conflict ancestries had 43, 48 and 80
rows. Exhaustive binary and ternary evaluation, without sign breaking,
shrinks them to 32 (midpoint), 26 (order 1053) and 42 (order 351).
Each is minimal under single-row deletion. The mask files use bit i for
site i. The two field actions share precisely the same weights on the
27 sites when the fixed bit is present, namely r, r+12 and r+24 for
r = 0, 1, 2, 3. Once the 27-site pair is forced, both extensions are
symmetric quadratics added to the respective cubics, since each action
is transitive on unordered pairs. The binary value repeats every four
weights and has a zero residue because the cubic coefficient is one.
Adding 12 preserves the lower ternary terms and increments the third
binomial coefficient by one modulo three. The three weights in the zero
residue therefore include a common zero.

None of these cores gives an unrestricted obstruction. Even after full
orbit expansion they omit at least one singleton. Ignore its coordinate
and use e1+e2+e3 over F2 and e3-e2 over F3 on the other 27. This works
on every nonempty subset except the ignored singleton. In particular
**every symmetry-free subset certificate must include all 28 singletons**.

## Replay

From the repository root with assertions enabled and Lean's CaDiCaL installed,
use an empty output directory. If using the saved archive, unpack it into
the directory and skip `generate` and `solve`. The check regenerates the
permutations, CNFs and row maps and compares them byte for byte before
replaying the proofs and checking the three cores.

```sh
out=.lake/work/odd28-replay
mkdir -p "$out"
c++ -O3 -std=c++17 -pthread experiments/orbit28.cpp -o "$out/run"
python3 -B experiments/odd_order28.py "$out" generate
python3 -B experiments/odd_order28.py "$out" solve
python3 -B experiments/odd_order28.py "$out" check
```
