# Wave 22B: Fourier, Gowers, and equidistribution versus Tardos–Barrington

This note records a direct test of the following attack on the mod-6 weak-OR
degree. The attack does **not** break the 1998 bound
\(\Delta(\mathrm{OR}_N,6)=\Omega(\log N)\). Every numerical claim below is
checked by `verify.py` and `verify_records.c`.

A weak-OR pair on \(N\) Boolean variables is a pair \((q,F)\), with \(q\) over
\(\mathbb F_2\) and \(F\) over \(\mathbb F_3\), both of degree at most \(d\), such
that \(q(0)=F(0)=0\) and \(Z(q)\cap Z(F)=\{0\}\). Equivalently, the CRT lift
\(P\) modulo 6 vanishes only at the origin.

## What was tested

The proposed argument has two sides.

1. **Randomness.** If \(q\) has high analytic rank over \(\mathbb F_2\), then
   \(Z(q)\) is supposed to be equidistributed for degree-\(d\) phases
   \(\zeta^{F(x)}\), \(\zeta=e^{2\pi i/3}\). The slice zero-density of \(F\)
   on \(Z(q)\) would then be near \(1/3\), while weak-OR forces that density
   to equal \(1/|Z(q)|\).
2. **Structure.** If \(q\) has low analytic rank, modern polynomial bounds
   relating analytic rank to partition rank (Milićević, Janzer; Cohen–Moshkovitz
   over large fields) would force a large structured subset of \(Z(q)\), after
   which the existing counting engine would apply.

Both sides were measured on the record families \(e_1+e_4\), \(e_1+e_4+e_5\),
the bent quadratic, \(e_1+e_2+e_3\), the BBR modulus-4 half, and parity, for
\(N=8,\dots,30\) and partner degrees \(2,3,4\).

## Proved and checked statements

### Theorem A (CRT indicator)

On Boolean inputs, \(P(x)\equiv 0\pmod 6\) if and only if \(q(x)=F(x)=0\).
Writing \(\omega=e^{2\pi i/6}\),
\[
  1_{P(x)=0}=\frac16\sum_{a=0}^{5}\omega^{aP(x)}.
\]
The identity is checked to floating error \(<10^{-9}\) on the degree-4 record
pair at \(N=8,10,12,14\).

### Theorem B (slice identity)

If \(Z(q)\cap Z(F)=\{0\}\), then
\[
  \sum_{x\in Z(q)}\bigl(1+\zeta^{F(x)}+\zeta^{2F(x)}\bigr)=3.
\]
This is equivalent to the unique common zero, not an extra obstruction: once
\(F\) avoids \(Z(q)\setminus\{0\}\), the identity holds automatically.

### Theorem C (record pairs, sharp)

Let \(F_3(x)=0\) if the Hamming weight is divisible by 3, and \(F_3(x)=1\)
otherwise. Then \(\deg_{\mathbb F_3}F_3=2\).

* \(e_1+e_4\) over \(\mathbb F_2\) has degree 4, and vanishes at weight \(w\)
  if and only if the bits of \(w\) satisfy \(\mathrm{bit}_0(w)=\mathrm{bit}_2(w)\).
  The pair \((e_1+e_4,F_3)\) is weak-OR for every \(N\le 14\). At \(N=15\)
  the weight-15 vector is a second common zero.
* \(e_1+e_4+e_5\) over \(\mathbb F_2\) has degree 5, and vanishes at weight
  \(w\) if and only if \(w\equiv 0\) or \(2\pmod 8\). The pair
  \((e_1+e_4+e_5,F_3)\) is weak-OR for every \(N\le 17\). At \(N=18\)
  the weight-18 vector is a second common zero.

On these pairs the slice zero-density of \(F_3\) on \(Z(q)\) equals
\(1/|Z(q)|\), which is already below \(0.05\) at \(N=8\) and far from \(1/3\).
Tardos–Barrington’s explicit envelope still allows these finite pairs:
\(n_{\max}(4)=154\) and \(n_{\max}(5)=377\).

### Theorem D (bent closed forms)

For the bent quadratic \(q=\sum_i x_{2i}x_{2i+1}\) on even \(N\),
\[
  |Z(q)|=2^{N-1}+2^{N/2-1},\qquad
  \sum_x(-1)^{q(x)}=2^{N/2}.
\]
The normalized Gowers value is \(\|(-1)^q\|_{U^2}^4=2^{-N}\) for
\(N=8,\dots,16\), and \(\|(-1)^q\|_{U^3}^8=1\) for \(N=8,10\). High
\(\mathbb F_2\) rank is therefore present. The same zero set does **not**
force every low-degree \(\mathbb F_3\) partner to have a unique zero: at
\(N=30\), the partner \(F_3\) vanishes on a \(0.3329\ldots\) fraction of
\(Z(q)\), within \(0.01\) of \(1/3\), and the common-zero count is
\(178754949\).

### Theorem E (origin duals)

For each listed family at \(N=8,9,10\), the unrestricted \(\mathbb F_3\)
origin degree of \(Z(q)\) is computed by exact linear algebra, and a dual
measure on \(Z(q)\) with vanishing moments through degree one less than the
origin degree is stored. In particular:

| family | \(N=8\) origin degree | \(N=10\) origin degree |
| --- | ---: | ---: |
| bent | 4 | 5 |
| \(e_1+e_4\) | 2 | 2 |
| \(e_1+e_4+e_5\) | 1 | 2 |
| \(e_1+e_2+e_3\) | 2 | 2 |
| parity | 4 | 5 |

The degree-2 partner \(F_3\) matches the origin degree of \(e_1+e_4\) at these
sizes. Bent zero sets are more expensive: origin degree 4 at \(N=8\) and 5 at
\(N=10\).

### Theorem F (Tardos–Barrington envelope)

The 1998 argument, specialised to modulus 6, gives
\[
  n(6,d)<(d+1)+2\sum_{i=1}^{d}(d+1-i)\binom{d+1}{i}.
\]
The resulting maxima begin \(5,20,59,154,377\) for \(d=1,\dots,5\). The
quadratic value \(n=21\) is impossible, matching the paper. Asymptotically
this is \(d=\Omega(\log N)\).

### Theorem G (rank plug-in threshold)

Cohen–Tal supplies a zero subspace of dimension \(m(N,d)\) for every binary
polynomial of degree at most \(d\). The counting engine rules out a weak-OR
partner of degree \(d\) once \(2^m>\sum_{j\le 2d}\binom{N}{j}\).

Checked values:

* For \(d=2\), the combination already contradicts weak-OR at
  \(N=64,128,256,1024,4096\).
* For \(d=3\), it contradicts at \(N=4096\), where \(m=89\).
* For \(d=\lfloor\log_2 N\rfloor\) and \(N\ge 64\), one has \(m\le 12\), and
  the counting budget is larger than \(2^m\). No contradiction appears.

Thus even the optimistic reading of the structure side — a guaranteed zero
subspace of Cohen–Tal dimension, followed by the counting engine — stops
producing a contradiction on the Tardos–Barrington scale \(d\sim\log N\).
Polynomial improvements in analytic-rank versus partition-rank change the
constants in the low-rank regime. They do not raise \(m(N,\lfloor\log_2 N\rfloor)\)
from \(O(1)\) to \(\omega((\log N)^2)\), which is what the counting engine
would need in order to beat \(\Omega(\log N)\).

## Why the randomness side does not close

Three independent gaps remain, and each is visible in the certificates.

1. **Characteristic.** Analytic rank of \(q\) over \(\mathbb F_2\) controls
   correlations of \(Z(q)\) with \(\mathbb F_2\) characters. The partner phase
   \(\zeta^{F(x)}\) is an \(\mathbb F_3\) character. Bias-versus-rank for \(q\)
   does not bound \(\lvert\mathbb E_{x\in Z(q)}\zeta^{F(x)}\rvert\).
2. **Adversarial partner.** Weak-OR asks for the existence of some degree-\(d\)
   \(F\) with a unique zero on \(Z(q)\). A density near \(1/3\) for one
   symmetric partner, as with bent \(q\) and \(F_3\) at \(N=30\), says nothing
   about every partner. The record pairs exhibit partners whose slice density
   is exactly \(1/|Z(q)|\).
3. **Hypothesis strength.** The statement “every degree-\(d\) \(F\) has zero
   density near \(1/3\) on \(Z(q)\)” already implies that no weak-OR pair of
   that degree exists, once \(|Z(q)|\ge 4\). In the range where BBR pairs
   exist, the statement is false. Using it as a lemma therefore requires a
   new proof of the lower bound, not a citation of Green–Tao,
   Kaufman–Lovett, or Bhowmick–Lovett.

The mixed Gowers \(U^2\) values of \((-1)^{q(x)}\zeta^{F(x)}\) are recorded
for \(N=8,\dots,16\). They measure bias of a joint phase. They do not, by
themselves, produce a lower bound stronger than Theorem F.

## Comparison with \(\Omega(\log N)\)

| bound | form | status in this wave |
| --- | --- | --- |
| Tardos–Barrington 1998 | \(d=\Omega(\log N)\) | still the unrestricted envelope |
| Record pair \(e_1+e_4\) | degree 4 up to \(N=14\) | construction, below the envelope |
| Record pair \(e_1+e_4+e_5\) | degree 5 up to \(N=17\) | construction, below the envelope |
| Cohen–Tal + counting, growing \(d\sim\log N\) | subspace dimension \(O(1)\) | does not beat \(\Omega(\log N)\) |
| Fourier / Gowers plug-in | claimed \(\omega(\log N)\) | not obtained |

No checked inequality in this wave implies \(d=\Omega((\log N)^{1+\varepsilon})\)
or \(d=\Omega(N^\varepsilon)\).

## Replay

```
python3 -B experiments/wave22b_fourier_gowers/analyze.py
python3 -B experiments/wave22b_fourier_gowers/verify.py
gcc -O2 -std=c11 -o /tmp/verify_records experiments/wave22b_fourier_gowers/verify_records.c
/tmp/verify_records --self-test
```

`verify.py` prints `VERIFIED` and `TAMPER_REJECTED`. The C checker prints the
same two lines under `--self-test`. Each script is written to finish inside
three minutes.
