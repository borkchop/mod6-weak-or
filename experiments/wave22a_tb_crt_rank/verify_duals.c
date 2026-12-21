/* Independent C verifier for Wave 22A dual certificates.
 * Recomputes every F3 moment and rejects a tampered witness.
 *
 * Build: gcc -O2 -std=c11 -Wall -Wextra -o verify_duals_c verify_duals.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <dirent.h>

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static int binom_mod2(int n, int k) {
    if (k < 0 || k > n) return 0;
    /* Lucas: C(n,k) mod 2 is 1 iff k is subset of n in binary. */
    return ((n & k) == k) ? 1 : 0;
}

static int q_eval(const char *fam, int d, int n, unsigned mask) {
    int w = popcnt(mask);
    if (strcmp(fam, "e_d") == 0) return binom_mod2(w, d);
    if (strcmp(fam, "disjoint_d_monomials") == 0) {
        int blocks = n / d, parity = 0;
        for (int b = 0; b < blocks; b++) {
            unsigned m = 0;
            for (int t = 0; t < d; t++) m |= 1u << (b * d + t);
            if ((mask & m) == m) parity ^= 1;
        }
        return parity;
    }
    if (strcmp(fam, "e2_plus_e1") == 0) {
        int c2 = w * (w - 1) / 2;
        return (w + c2) & 1;
    }
    if (strcmp(fam, "two_block_parity_or") == 0) {
        int h = n / 2, pa = 0, pb = 0;
        for (int i = 0; i < h; i++) pa ^= (mask >> i) & 1;
        for (int i = h; i < n; i++) pb ^= (mask >> i) & 1;
        return pa | pb;
    }
    return -1;
}

static int parse_meta(const char *line, const char *key, char *out, int outsz) {
    const char *p = strstr(line, key);
    if (!p) return 0;
    p += strlen(key);
    int i = 0;
    while (*p && *p != ' ' && *p != '\n' && i + 1 < outsz) out[i++] = *p++;
    out[i] = 0;
    return 1;
}

static int check_file(const char *path, int tamper) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 1;
    char line[256];
    int ns = -1, N = -1, K = -1, d = -1;
    char fam[64] = {0}, kind[64] = {0};
    unsigned *xs = NULL;
    int *ws = NULL;
    int got = 0, origin = 0;
    while (fgets(line, sizeof line, fp)) {
        if (strncmp(line, "DUAL ", 5) == 0) {
            ns = atoi(line + 5);
            xs = calloc(ns, sizeof(unsigned));
            ws = calloc(ns, sizeof(int));
            continue;
        }
        if (line[0] == '#') {
            char buf[64];
            if (parse_meta(line, "N=", buf, sizeof buf)) N = atoi(buf);
            if (parse_meta(line, "K=", buf, sizeof buf)) K = atoi(buf);
            if (parse_meta(line, "d=", buf, sizeof buf)) d = atoi(buf);
            parse_meta(line, "family=", fam, sizeof fam);
            parse_meta(line, "kind=", kind, sizeof kind);
            continue;
        }
        if (!line[0] || line[0] == '\n') continue;
        unsigned x; int w;
        if (sscanf(line, "%u %d", &x, &w) != 2) { fclose(fp); return 2; }
        if (got >= ns) { fclose(fp); return 3; }
        xs[got] = x; ws[got] = w; got++;
    }
    fclose(fp);
    if (ns < 0 || got != ns || N < 0 || K < 0) return 4;
    if (tamper && ns > 0) ws[0] = (ws[0] == 1) ? 2 : 1;

    /* moments[mask] for masks of popcount <= K, stored densely by rank. Not needed:
     * accumulate into a map via scanning monomials after building support dict.
     * For N<=24, allocate 1<<N bytes of mu. */
    if (N > 24) return 5;
    unsigned lim = 1u << N;
    unsigned char *mu = calloc(lim, 1);
    if (!mu) return 6;
    for (int i = 0; i < ns; i++) {
        if (xs[i] >= lim) { free(mu); free(xs); free(ws); return 7; }
        if (ws[i] != 1 && ws[i] != 2) { free(mu); free(xs); free(ws); return 8; }
        if (q_eval(fam, d, N, xs[i]) != 0) { free(mu); free(xs); free(ws); return 9; }
        if (mu[xs[i]]) { free(mu); free(xs); free(ws); return 10; }
        mu[xs[i]] = (unsigned char)ws[i];
        if (xs[i] == 0) origin = ws[i];
    }
    if (!origin) { free(mu); free(xs); free(ws); return 11; }

    /* Check every monomial of degree <= K by scanning the support only. */
    int tested = 0;
    int mom = 0;
    for (int i = 0; i < ns; i++) mom += ws[i];
    if (mom % 3) { free(mu); free(xs); free(ws); return 12; }
    tested++;
    unsigned idx[24];
    for (int deg = 1; deg <= K; deg++) {
        for (int i = 0; i < deg; i++) idx[i] = i;
        for (;;) {
            unsigned m = 0;
            for (int i = 0; i < deg; i++) m |= 1u << idx[i];
            mom = 0;
            for (int i = 0; i < ns; i++) if ((xs[i] & m) == m) mom += ws[i];
            if (mom % 3) { free(mu); free(xs); free(ws); return 13; }
            tested++;
            int t = deg - 1;
            while (t >= 0 && idx[t] == (unsigned)(N - deg + t)) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < deg; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    free(mu); free(xs); free(ws);
    (void)tested;
    (void)kind;
    return 0;
}

int main(int argc, char **argv) {
    const char *dir = argc > 1 ? argv[1] : "certificates";
    DIR *dp = opendir(dir);
    if (!dp) { perror(dir); return 1; }
    int ok = 0, tamper_ok = 0, bad = 0;
    struct dirent *de;
    char path[512];
    while ((de = readdir(dp))) {
        size_t L = strlen(de->d_name);
        if (L < 6 || strcmp(de->d_name + L - 5, ".dual") != 0) continue;
        snprintf(path, sizeof path, "%s/%s", dir, de->d_name);
        int rc = check_file(path, 0);
        if (rc != 0) {
            fprintf(stderr, "FAIL %s rc=%d\n", path, rc);
            bad++;
            continue;
        }
        ok++;
        int tr = check_file(path, 1);
        if (tr == 0) {
            fprintf(stderr, "TAMPER ACCEPTED %s\n", path);
            bad++;
        } else {
            tamper_ok++;
        }
    }
    closedir(dp);
    if (bad || ok == 0) {
        printf("VERIFY_C FAIL ok=%d bad=%d\n", ok, bad);
        return 1;
    }
    printf("VERIFIED duals_c=%d\n", ok);
    printf("TAMPER_REJECTED duals_c=%d\n", tamper_ok);
    return 0;
}
