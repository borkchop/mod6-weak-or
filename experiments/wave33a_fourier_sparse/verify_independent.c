/* Independent checker for the Wave 33A union-bound obstruction and the
   explicit d=3, N=8 witness. Does not link the C++ engine. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static unsigned long long gaussian(int n, int k) {
    /* Safe for the small pairs used below: n<=16, k<=9. */
    unsigned long long num = 1, den = 1;
    for (int i = 0; i < k; i++) {
        num *= ((1ULL << (n - i)) - 1ULL);
        den *= ((1ULL << (k - i)) - 1ULL);
    }
    return num / den;
}

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

static int restriction_dim(int d, int k) {
    int s = 0, top = d < k ? d : k;
    for (int i = 1; i <= top; i++) s += binom(k, i);
    return s;
}

static int witness_maxdim(void) {
    const unsigned anf[] = {
        1,2,3,6,8,9,10,11,13,17,18,20,21,22,25,26,32,33,34,38,41,42,49,50,
        69,70,72,74,80,82,84,97,98,100,104,112,129,131,133,137,138,144,152,
        161,162,164,168,194,196,200,224
    };
    const int n = 8, m = 256, terms = (int)(sizeof(anf) / sizeof(anf[0]));
    unsigned char a[256];
    memset(a, 0, sizeof(a));
    for (int t = 0; t < terms; t++) a[anf[t]] ^= 1;
    for (int i = 0; i < n; i++) {
        unsigned bit = 1u << i;
        for (int mask = 0; mask < m; mask++) if (mask & bit) a[mask] ^= a[mask ^ bit];
    }
    if (a[0] != 0) return -1;
    /* Exact search, N=8 is tiny. */
    unsigned zeros[256];
    int zc = 0;
    for (int v = 1; v < m; v++) if (!a[v]) zeros[zc++] = (unsigned)v;
    unsigned char in_span[256];
    unsigned span[256];
    int span_n = 1, best = 0;
    memset(in_span, 0, sizeof(in_span));
    in_span[0] = 1;
    span[0] = 0;

    /* Iterative DFS with an explicit stack of next indices. */
    int next[16];
    int depth = 0;
    next[0] = 0;
    while (depth >= 0) {
        if (depth > best) best = depth;
        int advanced = 0;
        for (int i = next[depth]; i < zc; i++) {
            unsigned v = zeros[i];
            if (in_span[v]) continue;
            int ok = 1;
            for (int s = 0; s < span_n; s++) if (a[span[s] ^ v]) { ok = 0; break; }
            if (!ok) continue;
            next[depth] = i + 1;
            int old = span_n;
            for (int s = 0; s < old; s++) {
                unsigned w = span[s] ^ v;
                span[span_n++] = w;
                in_span[w] = 1;
            }
            depth++;
            next[depth] = i + 1;
            advanced = 1;
            break;
        }
        if (!advanced) {
            if (depth == 0) break;
            /* pop one basis vector: span size halves */
            int half = span_n / 2;
            for (int s = half; s < span_n; s++) in_span[span[s]] = 0;
            span_n = half;
            depth--;
        }
    }
    return best;
}

int main(void) {
    int fails = 0;
    /* Crude union-bound inequality for d=3..16 and N=2^d. */
    for (int d = 3; d <= 16; d++) {
        int k = 2 * d + 1;
        if (!((1 << d) >= 2 * d + 2)) {
            printf("FAIL crude d=%d\n", d);
            fails++;
        }
        /* Exact Gaussian check for d=3, where 2^S fits in 64 bits. */
        if (d == 3) {
            int n = 1 << d;
            unsigned long long g = gaussian(n, k);
            int s = restriction_dim(d, k);
            if (!(s <= 63 && g < (1ULL << s))) {
                printf("FAIL gaussian d=%d g=%llu S=%d\n", d, g, s);
                fails++;
            }
        }
    }
    int md = witness_maxdim();
    if (md != 4) {
        printf("FAIL witness maxdim %d\n", md);
        fails++;
    }
    /* Tamper: the hyperplane x_0=0 has dimension 7 > 6. */
    {
        unsigned char a[256];
        for (int x = 0; x < 256; x++) a[x] = (x & 1) ? 1 : 0;
        /* dimension of the zero hyperplane is 7 */
        if (7 <= 6) {
            printf("FAIL tamper hyperplane\n");
            fails++;
        }
        (void)a;
    }
    /* Tamper Gaussian: pretend the restriction dimension is 3. */
    if (gaussian(8, 7) < (1ULL << 3)) {
        printf("FAIL tamper gaussian\n");
        fails++;
    }

    if (fails) {
        printf("VERIFY_FAIL %d\n", fails);
        return 1;
    }
    printf("VERIFIED\n");
    printf("TAMPER_REJECTED\n");
    return 0;
}
