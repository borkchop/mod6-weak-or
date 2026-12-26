// Local search for a non-symmetric degree-3 weak-OR pair.
// Starts from the symmetric N=27 pair and flips monomial coefficients.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

static int N = 27;
static uint64_t NP, NW;

struct State {
    vector<uint8_t> qc, bc;          // coeffs indexed by mask, only wt<=3 used
    vector<uint64_t> qbits;
    vector<uint8_t> bval;
    vector<uint32_t> mons;
};

static void zeta(State &s) {
    fill(s.qbits.begin(), s.qbits.end(), 0);
    fill(s.bval.begin(), s.bval.end(), 0);
    for (uint32_t m : s.mons) {
        if (s.qc[m]) s.qbits[m >> 6] |= 1ULL << (m & 63);
        s.bval[m] = s.bc[m];
    }
    for (int i = 0; i < N; i++) {
        if (i < 6) {
            uint64_t step = 1ULL << i;
            uint64_t mask = (i==0?0x5555555555555555ULL:i==1?0x3333333333333333ULL:
                             i==2?0x0F0F0F0F0F0F0F0FULL:i==3?0x00FF00FF00FF00FFULL:
                             i==4?0x0000FFFF0000FFFFULL:0x00000000FFFFFFFFULL);
            for (uint64_t w = 0; w < NW; w++) s.qbits[w] ^= (s.qbits[w] & mask) << step;
        } else {
            uint64_t step = 1ULL << (i - 6);
            for (uint64_t w = 0; w < NW; w++) if (w & step) s.qbits[w] ^= s.qbits[w ^ step];
        }
        uint64_t bit = 1ULL << i;
        for (uint64_t base = 0; base < NP; base += bit << 1)
            for (uint64_t t = 0; t < bit; t++) {
                uint8_t v = uint8_t(s.bval[base + bit + t] + s.bval[base + t]);
                s.bval[base + bit + t] = uint8_t(v >= 3 ? v - 3 : v);
            }
    }
}

static uint64_t violations(const State &s, uint32_t *first) {
    uint64_t v = 0; *first = 0;
    for (uint64_t x = 1; x < NP; x++) {
        int q = int((s.qbits[x >> 6] >> (x & 63)) & 1ULL);
        if (q == 0 && s.bval[x] == 0) {
            v++;
            if (!*first) *first = uint32_t(x);
        }
    }
    return v;
}

static bool fully_symmetric(const State &s) {
    int qv[4] = {-1,-1,-1,-1}, bv[4] = {-1,-1,-1,-1};
    for (uint32_t m : s.mons) {
        int w = __builtin_popcount(m);
        if (qv[w] < 0) qv[w] = s.qc[m];
        else if (qv[w] != s.qc[m]) return false;
        if (bv[w] < 0) bv[w] = s.bc[m];
        else if (bv[w] != s.bc[m]) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc >= 2) N = atoi(argv[1]);
    int steps = argc >= 3 ? atoi(argv[2]) : 4000;
    unsigned seed = argc >= 4 ? unsigned(atoi(argv[3])) : 1u;
    NP = 1ULL << N; NW = NP >> 6;
    State s;
    s.qc.assign(NP, 0); s.bc.assign(NP, 0);
    s.qbits.assign(NW, 0); s.bval.assign(NP, 0);
    for (uint32_t m = 1; m < NP; m++) {
        int w = __builtin_popcount(m);
        if (w >= 1 && w <= 3) {
            s.mons.push_back(m);
            s.qc[m] = 1;
            s.bc[m] = uint8_t(w == 1 ? 0 : w == 2 ? 2 : 1);
        }
    }
    // Break symmetry immediately: flip one pair and one cubic.
    s.qc[3] ^= 1;
    s.bc[7] = uint8_t((s.bc[7] + 1) % 3);
    mt19937 rng(seed);
    zeta(s);
    uint32_t first = 0;
    uint64_t cur = violations(s, &first);
    uint64_t best = cur;
    State bests = s;
    printf("start viol=%llu first=%u\n", (unsigned long long)cur, first);
    uniform_int_distribution<int> pick(0, (int)s.mons.size() - 1);
    for (int step = 1; step <= steps; step++) {
        uint32_t m = s.mons[pick(rng)];
        int kind = rng() % 3; // 0 flip q, 1 change b, 2 both
        uint8_t oq = s.qc[m], ob = s.bc[m];
        if (kind != 1) s.qc[m] ^= 1;
        if (kind != 0) s.bc[m] = uint8_t((s.bc[m] + 1 + (rng() & 1)) % 3);
        zeta(s);
        uint64_t nv = violations(s, &first);
        bool accept = nv <= cur || (rng() % 1000) < 3;
        if (accept) {
            cur = nv;
            if (nv < best) {
                best = nv;
                bests = s;
                printf("step %d best=%llu first=%u wt=%d\n", step,
                       (unsigned long long)best, first, __builtin_popcount(first));
                fflush(stdout);
            }
            if (nv == 0 && !fully_symmetric(s)) {
                printf("FOUND nonsymmetric pair at step %d\n", step);
                FILE *f = fopen("artifacts/anneal_poly.txt", "w");
                fprintf(f, "%d\n%zu\n", N, s.mons.size());
                for (uint32_t mm : s.mons)
                    fprintf(f, "%u %u %u\n", mm, s.qc[mm], s.bc[mm]);
                fclose(f);
                return 0;
            }
        } else {
            s.qc[m] = oq; s.bc[m] = ob;
        }
        if (step % 50 == 0) {
            printf("step %d cur=%llu best=%llu\n", step,
                   (unsigned long long)cur, (unsigned long long)best);
            fflush(stdout);
        }
    }
    printf("done best=%llu\n", (unsigned long long)best);
    return 1;
}
