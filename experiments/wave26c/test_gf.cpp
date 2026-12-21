#include "gf.hpp"
#include <iostream>
#include <cassert>

int main() {
    for (int k = 2; k <= 8; k++) {
        GF2k F(k);
        int n = (1 << k) - 1;
        // g^n = 1, and trace is F2-linear, Tr(1) = k mod 2
        if (F.pow(F.exp[1], n) != 1) {
            std::cerr << "pow fail k=" << k << "\n";
            return 1;
        }
        if ((int)F.trace(1) != (k & 1)) {
            std::cerr << "trace1 fail k=" << k << " got " << F.trace(1) << "\n";
            return 1;
        }
        for (uint32_t a = 0; a < (1u << k); a++) {
            if (F.norm(a) != (a ? 1u : 0u)) return 1;
            uint32_t t = F.trace(a);
            if (t > 1) return 1;
        }
        // linearity of trace
        for (int i = 0; i < 20; i++) {
            uint32_t a = (i * 17 + 3) & F.mask;
            uint32_t b = (i * 29 + 5) & F.mask;
            if (F.trace(a ^ b) != (F.trace(a) ^ F.trace(b))) {
                std::cerr << "trace lin fail\n";
                return 1;
            }
        }
    }
    for (int l = 1; l <= 4; l++) {
        GF3l F(l);
        int n = F.Q - 1;
        if (F.pow(F.exp[1], n) != 1) {
            std::cerr << "F3 pow fail l=" << l << "\n";
            return 1;
        }
        // trace lands in F3
        for (int a = 0; a < F.Q; a++) {
            int t = F.trace(a);
            if (t < 0 || t > 2) {
                std::cerr << "F3 trace range l=" << l << " a=" << a << " t=" << t << "\n";
                return 1;
            }
            int qc = F.quadratic_char(a);
            if (a == 0 && qc != 0) return 1;
            if (a && qc != 1 && qc != 2) {
                std::cerr << "qc fail l=" << l << " a=" << a << " qc=" << qc << "\n";
                return 1;
            }
        }
        // Tr(1) = l mod 3
        if (F.trace(1) != (l % 3)) {
            std::cerr << "F3 trace1 l=" << l << " got " << F.trace(1) << "\n";
            return 1;
        }
    }
    std::cout << "GF_OK\n";
    return 0;
}
