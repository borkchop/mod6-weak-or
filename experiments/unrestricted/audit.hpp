// Check every exclusion without trusting the radical decomposition, rank,
// pivot logic, or the choice of characters. Each lane is a separate F3 weight.
namespace audit {
struct Weight {
    U one, two;
    Weight operator-() const { return {two, one}; }
    Weight operator+(Weight b) const {
        U same = (one & b.one) | (two & b.two);
        U nz = ((one | two) ^ (b.one | b.two)) | same;
        U negative = ((two ^ b.two) | (one & b.one)) & nz;
        return {nz & ~negative, negative};
    }
    bool active() const { return one | two; }
};
int image[M], phase[M];
bool covered[M];
Weight weights[M];

void start(U code) {
    // Evaluate directly from the input edges, independent of Q[] and A[].
    int neighbors[N] = {};
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < j; ++i)
            if (code >> (j * (j - 1) / 2 + i) & 1) {
                neighbors[i] |= 1 << j;
                neighbors[j] |= 1 << i;
            }
    for (int x = 0; x < M; ++x) {
        int t = 0, q = 0;
        for (int j = 0; j < N; ++j)
            if (x >> j & 1) {
                t ^= neighbors[j];
                q ^= __builtin_parity(x & neighbors[j] & ((1 << j) - 1));
            }
        image[x] = t;
        phase[x] = q;
        covered[x] = false;
    }
}

// Pick 64 combinations of the free columns. Failure to cover any rejected
// origin, even by chance, is a hard audit failure.
U random_word() {
    static U x = 0x328abdeccdef0123ULL;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}
void check(int L, int side, int key, const int *w, int nw, const int *points, int nc) {
    Weight f[M] = {};
    for (int i = 0; i < nc; ++i)
        if (pivot[i] < 0) {
            U a = random_word(), b = random_word();
            weights[i] = {a & ~b, b & ~a};
        }
    for (int i = 0; i < nc; ++i) {
        Weight t{};
        if (pivot[i] < 0)
            t = weights[i];
        else {
            auto row = mat[pivot[i]];
            for (int j = 0; j < (nc + 63) / 64; ++j) {
                for (U bits = row[j].pos | row[j].neg; bits; bits &= bits - 1) {
                    int k = __builtin_ctzll(bits);
                    Weight a = weights[j * 64 + k];
                    t = t + ((row[j].pos >> k & 1) ? -a : a);
                }
            }
        }
        f[points[i]] = t;
    }
    for (int j = 0; j < nw; ++j) {
        bool neg = key >> (nw - 1 - j) & 1;
        for (int x = 0; x < M; ++x)
            if (f[x].active() && !f[x ^ w[j]].active())
                f[x ^ w[j]] = neg ? -f[x] : f[x];
    }
    for (int x = 0; x < M; ++x)
        if (f[x].active()) {
            if ((phase[x] ^ __builtin_parity(x & L)) != side)
                abort();
            covered[L ^ image[x]] = true;
        }
    for (int step = 1; step < M; step *= 2)
        for (int j = 0; j < M; j += 2 * step)
            for (int k = j; k < j + step; ++k) {
                Weight a = f[k], b = f[k + step];
                f[k] = a + b;
                f[k + step] = a + (-b);
            }
    for (int x = 0; x < M; ++x)
        if (__builtin_popcount(x) <= 4 && f[x].active())
            abort();
}
void finish(U code) {
    for (int c = 0; c < M; ++c)
        if (!covered[c]) {
            fprintf(stderr, "uncovered: %llu %d\n", code, c);
            abort();
        }
}
} // namespace audit
