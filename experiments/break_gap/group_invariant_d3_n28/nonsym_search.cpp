// Incremental min-conflicts search for a non-symmetric degree-3 weak-OR pair.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

static int N;
static uint64_t NP;

struct Search {
    vector<uint8_t> qc, bc, qv, bv;
    vector<uint32_t> mons;
    uint64_t viol = 0;

    void rebuild() {
        qv = qc; bv = bc;
        for (int i = 0; i < N; i++) {
            uint64_t bit = 1ULL << i;
            for (uint64_t x = 0; x < NP; x++) if (x & bit) {
                qv[x] ^= qv[x ^ bit];
                uint8_t s = uint8_t(bv[x] + bv[x ^ bit]);
                bv[x] = uint8_t(s >= 3 ? s - 3 : s);
            }
        }
        viol = 0;
        for (uint64_t x = 1; x < NP; x++) if (!qv[x] && !bv[x]) viol++;
    }

    void flip_q(uint32_t m) {
        qc[m] ^= 1;
        // q evaluation toggles on every superset of m
        uint64_t mask = ((1ULL << N) - 1) ^ m;
        // iterate supersets of m
        for (uint64_t s = 0;; s = (s + 1) & mask) {
            uint64_t x = s | m;
            uint8_t oldq = qv[x], oldb = bv[x];
            qv[x] ^= 1;
            if (x) {
                bool was = !oldq && !oldb;
                bool now = !qv[x] && !bv[x];
                if (was && !now) viol--;
                if (!was && now) viol++;
            }
            if (s == mask) break;
        }
    }

    void set_b(uint32_t m, uint8_t val) {
        int delta = (int(val) - int(bc[m]) + 3) % 3;
        if (!delta) return;
        bc[m] = val;
        uint64_t mask = ((1ULL << N) - 1) ^ m;
        for (uint64_t s = 0;; s = (s + 1) & mask) {
            uint64_t x = s | m;
            uint8_t oldq = qv[x], oldb = bv[x];
            uint8_t nb = uint8_t(bv[x] + delta);
            bv[x] = uint8_t(nb >= 3 ? nb - 3 : nb);
            if (x) {
                bool was = !oldq && !oldb;
                bool now = !qv[x] && !bv[x];
                if (was && !now) viol--;
                if (!was && now) viol++;
            }
            if (s == mask) break;
        }
    }

    bool symmetric() const {
        int qk[4] = {-1,-1,-1,-1}, bk[4] = {-1,-1,-1,-1};
        for (uint32_t m : mons) {
            int w = __builtin_popcount(m);
            if (qk[w] < 0) qk[w] = qc[m]; else if (qk[w] != qc[m]) return false;
            if (bk[w] < 0) bk[w] = bc[m]; else if (bk[w] != bc[m]) return false;
        }
        return true;
    }
};

int main(int argc, char **argv) {
    N = argc >= 2 ? atoi(argv[1]) : 26;
    int steps = argc >= 3 ? atoi(argv[2]) : 20000;
    unsigned seed = argc >= 4 ? unsigned(atoi(argv[3])) : 1u;
    NP = 1ULL << N;
    Search s;
    s.qc.assign(NP, 0); s.bc.assign(NP, 0);
    s.qv.assign(NP, 0); s.bv.assign(NP, 0);
    for (uint32_t m = 1; m < NP; m++) {
        int w = __builtin_popcount(m);
        if (w >= 1 && w <= 3) {
            s.mons.push_back(m);
            s.qc[m] = 1;
            s.bc[m] = uint8_t(w == 1 ? 0 : w == 2 ? 2 : 1);
        }
    }
    s.rebuild();
    printf("start N=%d viol=%llu symmetric=%d\n", N, (unsigned long long)s.viol, s.symmetric());
    fflush(stdout);
    mt19937 rng(seed);
    uniform_int_distribution<int> pick(0, (int)s.mons.size() - 1);
    uint64_t best = s.viol;
    for (int step = 1; step <= steps; step++) {
        uint32_t m = s.mons[pick(rng)];
        uint8_t oq = s.qc[m], ob = s.bc[m];
        uint64_t before = s.viol;
        int kind = rng() % 3;
        if (kind != 1) s.flip_q(m);
        if (kind != 0) s.set_b(m, uint8_t(rng() % 3));
        bool accept = (s.viol < before) || (s.viol == before && (rng() % 20 == 0)) || (rng() % 400 == 0);
        if (!accept) {
            // revert
            if (s.qc[m] != oq) s.flip_q(m);
            if (s.bc[m] != ob) s.set_b(m, ob);
        }
        if (s.viol < best) {
            best = s.viol;
            printf("step %d best=%llu\n", step, (unsigned long long)best);
            fflush(stdout);
        }
        if (s.viol == 0 && !s.symmetric()) {
            printf("FOUND nonsymmetric valid pair at step %d\n", step);
            FILE *f = fopen("artifacts/nonsym_poly.txt", "w");
            fprintf(f, "%d\n%zu\n", N, s.mons.size());
            for (uint32_t mm : s.mons) fprintf(f, "%u %u %u\n", mm, s.qc[mm], s.bc[mm]);
            fclose(f);
            return 0;
        }
        if (step % 500 == 0) {
            printf("step %d viol=%llu best=%llu\n", step, (unsigned long long)s.viol, (unsigned long long)best);
            fflush(stdout);
        }
    }
    printf("done best=%llu\n", (unsigned long long)best);
    return 1;
}
