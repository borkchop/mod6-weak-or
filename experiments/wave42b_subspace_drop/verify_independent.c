/* Independent checker for Wave 42B certificates.
 * Rebuilds stored subspace bases and recomputes F3 origin degree.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p; k /= p;
    }
    return res;
}
static int pc(uint64_t x) { return __builtin_popcountll(x); }
static int linear_q(uint64_t x) { return pc(x) & 1; }
static int linear_F(uint64_t x) { return pc(x) % 3; }
static int cubic_q(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 1, 2) ^ choose_mod(w, 2, 2) ^ choose_mod(w, 3, 2)) & 1;
}
static int cubic_F(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 2, 3) + 2 * choose_mod(w, 3, 3)) % 3;
}
static int quart_q(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 1, 2) ^ choose_mod(w, 2, 2) ^ choose_mod(w, 3, 2) ^ choose_mod(w, 4, 2)) & 1;
}
static int quart_F(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 2, 3) + choose_mod(w, 3, 3) + choose_mod(w, 4, 3)) % 3;
}
static int two_q(uint64_t x) {
    int wa = pc(x & 31u), wb = pc(x >> 5);
    return (wa & 1) | (wb & 1);
}
static int two_F(uint64_t x) {
    int wa = pc(x & 31u), wb = pc(x >> 5);
    return (wa * wa + wb * wb) % 3;
}

static int next_comb(int *c, int k, int N) {
    int i = k - 1;
    while (i >= 0 && c[i] == N - k + i) i--;
    if (i < 0) return 0;
    c[i]++;
    for (int j = i + 1; j < k; j++) c[j] = c[j - 1] + 1;
    return 1;
}

static int origin_degree(int N, const uint64_t *V, int nV, int maxD) {
    uint8_t **basis = calloc((size_t)nV, sizeof(uint8_t *));
    int *piv = malloc(sizeof(int) * (size_t)nV);
    int rank = 0;
    uint8_t *col = malloc((size_t)nV);
    uint8_t *work = malloc((size_t)nV);
    uint8_t *target = malloc((size_t)nV);
    for (int i = 0; i < nV; i++) target[i] = (V[i] == 0) ? 1 : 0;
    int found = -1, comb[20];
    for (int D = 0; D <= maxD; D++) {
        if (D == 0) {
            for (int i = 0; i < nV; i++) col[i] = 1;
            goto reduce;
        }
        for (int i = 0; i < D; i++) comb[i] = i;
        while (1) {
            uint64_t m = 0;
            for (int i = 0; i < D; i++) m |= 1ULL << comb[i];
            for (int i = 0; i < nV; i++) col[i] = ((V[i] & m) == m) ? 1 : 0;
        reduce:
            for (int b = 0; b < rank; b++) {
                uint8_t f = col[piv[b]];
                if (!f) continue;
                for (int i = 0; i < nV; i++) {
                    int val = (int)col[i] - (int)f * (int)basis[b][i];
                    val %= 3; if (val < 0) val += 3;
                    col[i] = (uint8_t)val;
                }
            }
            int p = -1;
            for (int i = 0; i < nV; i++) if (col[i]) { p = i; break; }
            if (p >= 0) {
                uint8_t inv = col[p] == 1 ? 1 : 2;
                uint8_t *row = malloc((size_t)nV);
                for (int i = 0; i < nV; i++) row[i] = (uint8_t)((col[i] * inv) % 3);
                for (int b = 0; b < rank; b++) {
                    uint8_t f = basis[b][p];
                    if (!f) continue;
                    for (int i = 0; i < nV; i++) {
                        int val = (int)basis[b][i] - (int)f * (int)row[i];
                        val %= 3; if (val < 0) val += 3;
                        basis[b][i] = (uint8_t)val;
                    }
                }
                basis[rank] = row;
                piv[rank++] = p;
            }
            if (D == 0) break;
            if (!next_comb(comb, D, N)) break;
        }
        memcpy(work, target, (size_t)nV);
        for (int b = 0; b < rank; b++) {
            uint8_t f = work[piv[b]];
            if (!f) continue;
            for (int i = 0; i < nV; i++) {
                int val = (int)work[i] - (int)f * (int)basis[b][i];
                val %= 3; if (val < 0) val += 3;
                work[i] = (uint8_t)val;
            }
        }
        int in = 1;
        for (int i = 0; i < nV; i++) if (work[i]) in = 0;
        if (in) { found = D; break; }
    }
    for (int b = 0; b < rank; b++) free(basis[b]);
    free(basis); free(piv); free(col); free(work); free(target);
    return found;
}

static int span_basis(const uint64_t *B, int nb, uint64_t *V) {
    int nV = 1 << nb;
    for (int mask = 0; mask < nV; mask++) {
        uint64_t x = 0;
        for (int i = 0; i < nb; i++) if ((mask >> i) & 1) x ^= B[i];
        V[mask] = x;
    }
    return nV;
}

static int separated(const uint64_t *V, int nV, int (*q)(uint64_t), int (*F)(uint64_t)) {
    for (int i = 0; i < nV; i++) {
        if (q(V[i])) return 0;
        int fv = F(V[i]);
        int P = (1 - (fv * fv) % 3) % 3;
        if (V[i] == 0) { if (P != 1) return 0; }
        else if (P != 0) return 0;
    }
    return 1;
}

/* Minimal JSON field readers for the certificate schema used here. */
static char *slurp(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *s = malloc((size_t)n + 1);
    if (fread(s, 1, (size_t)n, f) != (size_t)n) { fclose(f); free(s); return NULL; }
    s[n] = 0;
    fclose(f);
    return s;
}

static int json_int(const char *js, const char *key, int *out) {
    char pat[128];
    snprintf(pat, sizeof pat, "\"%s\"", key);
    const char *p = strstr(js, pat);
    if (!p) return 0;
    p = strchr(p + strlen(pat), ':');
    if (!p) return 0;
    *out = atoi(p + 1);
    return 1;
}

static int json_u64_array(const char *js, const char *key, uint64_t *out, int cap) {
    char pat[128];
    snprintf(pat, sizeof pat, "\"%s\"", key);
    const char *p = strstr(js, pat);
    if (!p) return -1;
    p = strchr(p, '[');
    if (!p) return -1;
    p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == ',' || *p == '\n' || *p == '\r' || *p == '\t') p++;
        if (*p == ']') break;
        if (n >= cap) return -1;
        out[n++] = strtoull(p, (char **)&p, 10);
    }
    return n;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    char *js = slurp("certificates.json");
    if (!js) { fprintf(stderr, "missing certificates.json\n"); return 1; }
    int fails = 0;

    /* Gate A / B witnesses, independent of the engine. */
    int bad = 0;
    for (uint64_t x = 1; x < 32; x++) if (linear_q(x) == 0 && linear_F(x) == 0) bad = 1;
    if (bad) fails++;
    bad = 0;
    for (int w = 1; w <= 6; w++) {
        uint64_t x = (1ULL << w) - 1ULL;
        if (linear_q(x) == 0 && linear_F(x) == 0) bad = w;
    }
    if (bad != 6) fails++;
    bad = 0;
    for (uint64_t x = 1; x < 1024; x++) if (two_q(x) == 0 && two_F(x) == 0) bad = 1;
    if (bad) fails++;
    for (int w = 1; w <= 27; w++) {
        uint64_t x = (1ULL << w) - 1ULL;
        if (cubic_q(x) == 0 && cubic_F(x) == 0) fails++;
    }
    {
        uint64_t x = (1ULL << 28) - 1ULL;
        if (!(cubic_q(x) == 0 && cubic_F(x) == 0)) fails++;
    }
    for (int w = 1; w <= 36; w++) {
        uint64_t x = (w == 64) ? ~0ULL : ((1ULL << w) - 1ULL);
        if (quart_q(x) == 0 && quart_F(x) == 0) fails++;
    }
    {
        uint64_t x = (1ULL << 37) - 1ULL;
        if (!(quart_q(x) == 0 && quart_F(x) == 0)) fails++;
    }

    /* Linear even subspace. */
    uint64_t V[4096];
    int nV = 0;
    for (uint64_t x = 0; x < 32; x++) if (!linear_q(x)) V[nV++] = x;
    int od = origin_degree(5, V, nV, 4);
    int expect = 0;
    if (!json_int(js, "linear5_origin", &expect) || od != expect || nV != 16) fails++;

    /* Two-block zero subspace. */
    nV = 0;
    for (uint64_t x = 0; x < 1024; x++) if (!two_q(x)) V[nV++] = x;
    od = origin_degree(10, V, nV, 6);
    if (!json_int(js, "two10_origin", &expect) || od != expect || nV != 256) fails++;
    if (!separated(V, nV, two_q, two_F)) fails++;

    uint64_t B[16];
    int nb = json_u64_array(js, "cubic27_nodrop_basis", B, 16);
    if (nb < 5) fails++;
    else {
        nV = span_basis(B, nb, V);
        if (!separated(V, nV, cubic_q, cubic_F)) fails++;
        od = origin_degree(27, V, nV, 6);
        if (!json_int(js, "cubic27_nodrop_origin", &expect) || od != expect) fails++;
        /* Cohen-Tal slice: first five basis vectors. */
        uint64_t S[32];
        span_basis(B, 5, S);
        int od5 = origin_degree(27, S, 32, 6);
        if (!json_int(js, "cubic27_nodrop_slice5_origin", &expect) || od5 != expect) fails++;
    }

    nb = json_u64_array(js, "cubic27_drop_basis", B, 16);
    if (nb < 5) fails++;
    else {
        nV = span_basis(B, nb, V);
        if (!separated(V, nV, cubic_q, cubic_F)) fails++;
        od = origin_degree(27, V, nV, 6);
        if (!json_int(js, "cubic27_drop_origin", &expect) || od != expect) fails++;
    }

    nb = json_u64_array(js, "quartic36_basis", B, 16);
    if (nb < 4) fails++;
    else {
        uint64_t *Q = malloc(sizeof(uint64_t) * (size_t)(1 << nb));
        nV = span_basis(B, nb, Q);
        if (!separated(Q, nV, quart_q, quart_F)) fails++;
        od = origin_degree(36, Q, nV, 8);
        if (!json_int(js, "quartic36_origin", &expect) || od != expect) fails++;
        free(Q);
    }

    int alpha = 1, omega = 1;
    if (!json_int(js, "alpha_lt_2", &alpha) || alpha != 0) fails++;
    if (!json_int(js, "omega_log", &omega) || omega != 0) fails++;

    free(js);
    if (fails) {
        printf("INDEPENDENT_FAIL %d\n", fails);
        return 1;
    }
    printf("INDEPENDENT_OK\n");
    return 0;
}
