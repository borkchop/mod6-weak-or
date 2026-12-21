// Independent rank checker for Wave 6A. Does not include engine.cpp.
// Moments use a zeta transform written separately from the scan engine.
// Ranks use uint8 Gaussian elimination over F3.
// Build: g++ -O3 -std=c++17 -o /tmp/wave6a_verify_rank verify_rank.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static vector<uint32_t> mons(int N, int K) {
    vector<uint32_t> cols(1, 0);
    vector<int> idx(K);
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) --t;
            if (t < 0) break;
            ++idx[t];
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return cols;
}

static vector<int> moments_zeta(int n, const string &q) {
    int L = 1 << n;
    vector<int> a(L, 0);
    for (int x = 1; x < L; x++) a[x] = (q[x] == '0');
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++)
            if ((mask & bit) == 0) a[mask] += a[mask | bit];
    }
    return a;
}

static int rank_u8(vector<vector<uint8_t>> &A) {
    if (A.empty()) return 0;
    int R = (int)A.size(), C = (int)A[0].size(), rank = 0;
    for (int col = 0; col < C && rank < R; col++) {
        int piv = -1;
        for (int r = rank; r < R; r++)
            if (A[r][col]) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        swap(A[piv], A[rank]);
        if (A[rank][col] == 2)
            for (int j = col; j < C; j++) A[rank][j] = (uint8_t)md(2 * A[rank][j]);
        for (int r = rank + 1; r < R; r++) {
            int f = A[r][col];
            if (!f) continue;
            for (int j = col; j < C; j++) A[r][j] = (uint8_t)md(A[r][j] - f * A[rank][j]);
        }
        rank++;
    }
    return rank;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: verify_rank N K [tamper]\n");
        return 1;
    }
    int n = atoi(argv[1]), K = atoi(argv[2]);
    int tamper = argc >= 4 ? atoi(argv[3]) : 0;
    string q;
    if (!(cin >> q) || (int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad q\n");
        return 1;
    }
    auto cols = mons(n, K);
    int M = (int)cols.size();
    auto mom = moments_zeta(n, q);
    if (tamper) mom[0] += 1;

    vector<vector<uint8_t>> G(M, vector<uint8_t>(M));
    for (int i = 0; i < M; i++)
        for (int j = 0; j < M; j++)
            G[i][j] = (uint8_t)md(mom[cols[i] | cols[j]]);
    int rankG = rank_u8(G);

    vector<vector<uint8_t>> pivots;
    int L = 1 << n;
    for (int x = 1; x < L; x++) {
        if (q[x] != '0') continue;
        vector<uint8_t> row(M);
        for (int j = 0; j < M; j++) row[j] = ((cols[j] & ~x) == 0) ? 1 : 0;
        for (auto &p : pivots) {
            int lead = 0;
            while (lead < M && p[lead] == 0) lead++;
            int f = row[lead];
            if (!f) continue;
            for (int j = lead; j < M; j++) row[j] = (uint8_t)md(row[j] - f * p[j]);
        }
        int lead = 0;
        while (lead < M && row[lead] == 0) lead++;
        if (lead == M) continue;
        if (row[lead] == 2)
            for (int j = lead; j < M; j++) row[j] = (uint8_t)md(2 * row[j]);
        pivots.push_back(std::move(row));
        if ((int)pivots.size() == M) break;
    }
    int rankE = (int)pivots.size();
    printf("RANK N=%d K=%d M=%d rankE=%d rankG=%d Delta=%d zeros_mom0=%d\n",
           n, K, M, rankE, rankG, rankE - rankG, mom[0]);
    return 0;
}
