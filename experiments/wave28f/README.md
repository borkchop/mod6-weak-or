# Wave 28F: prime-length finite-field traces

This note records the completed part of the biased-trace attack on mod-6
weak-OR pairs. The live target after the even-length obstruction was
degree `4` at prime `N=37`, then degree `5` at `N=59` and degree `6` at
`N=67`.

`verify.py` is the standalone checker. It does not enumerate those cubes.
`necklace37.cpp` is the unfinished `N=37` scanner. `scan.cpp` and
`prime_scan.cpp` are earlier drafts; the first prime-field modulus printed
by `prime_scan.cpp` is not the certified `F_{2^37}` polynomial.

See `RESULTS.md` for the locked facts and the negative capture verdict.
