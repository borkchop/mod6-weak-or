// Exhaustive non-symmetric degree-1 ceiling. alarm via timeout wrapper.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

static int eval_b(const std::vector<int>& c, int x) {
    int acc = 0;
    for (int i = 0; i < (int)c.size(); ++i) {
        if (x & (1 << i)) acc += c[i];
    }
    return acc % 3;
}

int main() {
    int ceiling = 0;
    for (int N = 1; N <= 8; ++N) {
        int nq = 1 << N;
        std::vector<std::vector<int>> bs;
        int total_b = 1;
        for (int i = 0; i < N; ++i) total_b *= 3;
        bs.reserve(total_b);
        for (int code = 0; code < total_b; ++code) {
            std::vector<int> c(N);
            int x = code;
            for (int i = 0; i < N; ++i) {
                c[i] = x % 3;
                x /= 3;
            }
            bs.push_back(std::move(c));
        }
        long long n_pairs = 0;
        int n_q_ok = 0;
        int ex_q = -1;
        std::vector<int> ex_b;
        for (int mask_q = 0; mask_q < nq; ++mask_q) {
            std::vector<int> zeros;
            for (int x = 1; x < (1 << N); ++x) {
                if (__builtin_parity(mask_q & x) == 0) {
                    zeros.push_back(x);
                }
            }
            bool q_ok = false;
            for (const auto& c : bs) {
                bool ok = true;
                for (int x : zeros) {
                    if (eval_b(c, x) == 0) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    ++n_pairs;
                    q_ok = true;
                    if (ex_q < 0) {
                        ex_q = mask_q;
                        ex_b = c;
                    }
                }
            }
            if (q_ok) ++n_q_ok;
        }
        std::cout << "N=" << N << " n_q_with_partner=" << n_q_ok
                  << " n_pairs=" << n_pairs;
        if (ex_q >= 0) {
            std::cout << " example_q=" << ex_q << " example_b=";
            for (int v : ex_b) std::cout << v;
            ceiling = N;
        }
        std::cout << "\n";
        if (n_pairs == 0 && N >= ceiling + 2) break;
    }
    std::cout << "N_star_1=" << ceiling << "\n";
    return 0;
}
