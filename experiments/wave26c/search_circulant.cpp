// Circulant quadratic/cubic weak-OR search over F2 and F3.
#include "anf.hpp"
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

using Clock = std::chrono::steady_clock;
static Clock::time_point DEADLINE;
static bool timed_out() { return Clock::now() > DEADLINE; }

static int BEST[6];

static void eval_circulant_quad(int N, int x, const std::vector<int>& lin_off,
                                int lin, int& out) {
    // out computed by caller
    (void)N; (void)x; (void)lin_off; (void)lin; (void)out;
}

static uint64_t check_pair(int N, const std::vector<uint8_t>& qv,
                           const std::vector<uint8_t>& Fv) {
    uint64_t bad = 0;
    for (int x = 1; x < (1 << N); x++)
        if (!qv[x] && !Fv[x]) bad++;
    return bad;
}

static void fill_quad(int N, int lin, const std::vector<int>& qc, int mod,
                      std::vector<uint8_t>& tab) {
    tab.assign(1 << N, 0);
    int H = N / 2;
    for (int x = 0; x < (1 << N); x++) {
        int v = 0;
        for (int i = 0; i < N; i++)
            if ((x >> i) & 1) v += lin;
        for (int k = 1; k <= H; k++) {
            if (!qc[k]) continue;
            for (int i = 0; i < N; i++) {
                int j = (i + k) % N;
                if (i < j || (k == H && N % 2 == 0)) {
                    // count each undirected circulant edge once
                }
                if (((x >> i) & 1) && ((x >> j) & 1) && i < j) v += qc[k];
                // the i<j condition misses wrap edges with i>j; handle wrap:
            }
        }
        // redo pairs cleanly
        v = 0;
        for (int i = 0; i < N; i++)
            if ((x >> i) & 1) v += lin;
        for (int i = 0; i < N; i++) {
            if (!((x >> i) & 1)) continue;
            for (int k = 1; k <= H; k++) {
                int j = (i + k) % N;
                if (j <= i) continue; // each pair once, k and N-k same offset class if we store both? 
                // store qc[k] for distance min(k,N-k)
                if (((x >> j) & 1)) v += qc[k];
            }
            // also j = i-k wrapped with j>i? already covered when we start at smaller index? 
            // pairs (i, i+k) with i+k < N covered; wrap pairs have j < i, missed.
        }
        // wrap pairs: i near end, j = i+k-N < i
        for (int i = 0; i < N; i++) {
            if (!((x >> i) & 1)) continue;
            for (int k = 1; k <= H; k++) {
                int j = i + k;
                if (j >= N) {
                    j -= N;
                    if (((x >> j) & 1)) v += qc[k];
                }
            }
        }
        tab[x] = (uint8_t)((v % mod + mod) % mod);
    }
}

// Cleaner pair loop
static void fill_quad2(int N, int lin, const std::vector<int>& qc, int mod,
                       std::vector<uint8_t>& tab) {
    tab.assign(1 << N, 0);
    for (int x = 0; x < (1 << N); x++) {
        int v = 0;
        for (int i = 0; i < N; i++)
            if ((x >> i) & 1) v += lin;
        for (int i = 0; i < N; i++) {
            if (!((x >> i) & 1)) continue;
            for (int j = i + 1; j < N; j++) {
                if (!((x >> j) & 1)) continue;
                int dist = j - i;
                int k = dist < N - dist ? dist : N - dist;
                v += qc[k];
            }
        }
        tab[x] = (uint8_t)((v % mod + mod) % mod);
    }
}

static void search_quad_circulant(int Nmax) {
    for (int N = 6; N <= Nmax; N++) {
        if (timed_out()) return;
        int H = N / 2;
        int qcount = 1 << (H + 1); // lin + H offsets, binary
        // F3: lin in 0..2, each offset in 0..2
        int fcount = 1;
        for (int i = 0; i < H + 1; i++) fcount *= 3;
        if ((long long)qcount * fcount > 4000000LL) {
            std::cout << "CIRC skip N=" << N << " qcount=" << qcount << " fcount=" << fcount
                      << "\n";
            continue;
        }
        std::vector<uint8_t> qv, Fv;
        int checked = 0, hits = 0;
        for (int qm = 0; qm < qcount; qm++) {
            if (timed_out()) return;
            int linq = qm & 1;
            std::vector<int> qc(H + 1, 0);
            for (int k = 1; k <= H; k++) qc[k] = (qm >> k) & 1;
            fill_quad2(N, linq, qc, 2, qv);
            if (qv[0]) continue;
            for (int fm = 0; fm < fcount; fm++) {
                int t = fm;
                int linf = t % 3;
                t /= 3;
                std::vector<int> fc(H + 1, 0);
                for (int k = 1; k <= H; k++) {
                    fc[k] = t % 3;
                    t /= 3;
                }
                fill_quad2(N, linf, fc, 3, Fv);
                checked++;
                if (check_pair(N, qv, Fv) == 0) {
                    int dq = anf_degree_f2(qv, N);
                    int dF = anf_degree_f3(Fv, N);
                    int D = std::max(dq, dF);
                    hits++;
                    if (D >= 1 && D <= 5 && N > BEST[D]) {
                        BEST[D] = N;
                        std::cout << "CIRC_BEST d=" << D << " N=" << N << " qm=" << qm
                                  << " fm=" << fm << " deg=(" << dq << "," << dF << ")\n";
                    }
                }
            }
        }
        std::cout << "CIRC N=" << N << " checked=" << checked << " hits=" << hits << "\n";
    }
}

int main(int argc, char** argv) {
    int seconds = 170;
    if (argc > 1) seconds = std::atoi(argv[1]);
    DEADLINE = Clock::now() + std::chrono::seconds(seconds);
    for (int i = 0; i < 6; i++) BEST[i] = 0;
    search_quad_circulant(14);
    std::cout << "CIRC_TIMEOUT " << (timed_out() ? 1 : 0) << "\nBEST";
    for (int d = 1; d <= 5; d++) std::cout << " d" << d << "=" << BEST[d];
    std::cout << "\n";
    return 0;
}
