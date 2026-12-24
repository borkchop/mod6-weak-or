# Wave 52B: F₃ null-certificate scaling

Exact checker and scans for the dual form of the ternary origin degree.

A set `Z` containing the origin admits an F₃ null certificate through degree `k`
when some `μ` supported on `Z` has `μ(0) ≠ 0` and vanishing moments through
degree `k`. This holds if and only if `o₃(Z) > k`.

```sh
gcc -O3 -march=native -o nullcert nullcert.c
./nullcert self
python3 verify_nullcert.py controls
./nullcert rank2 11 4
./nullcert constrank 11 4 4 800 11
./nullcert codim 11 2
```

`verify_nullcert.py` shares no code with `nullcert.c`. It rebuilds the
evaluation matrix and row-reduces over `F₃` with ordinary integers.

Recorded outputs are in `data/`.
