// Independent high-rank seeds for <4,4,4> over GF(2). No AlphaTensor/Chen data.
#pragma once
#include "gf2.hpp"

inline int bit4(int i, int j) { return i * 4 + j; }

inline void add_term(Scheme& S, uint16_t u, uint16_t v, uint16_t w) {
    if (!u || !v || !w || S.r >= MAXR) return;
    S.u[S.r] = u;
    S.v[S.r] = v;
    S.w[S.r] = w;
    S.r++;
}

inline Scheme schoolbook_444() {
    Scheme S{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++) {
                uint16_t u = (uint16_t)(1u << bit4(i, j));
                uint16_t v = (uint16_t)(1u << bit4(j, k));
                uint16_t w = (uint16_t)(1u << bit4(i, k));
                add_term(S, u, v, w);
            }
    return S;
}

// Place a 2x2 factor into a 4x4 matrix at block (bi, bj).
inline uint16_t embed_block(uint16_t f2, int bi, int bj) {
    uint16_t f = 0;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            if ((f2 >> (i * 2 + j)) & 1)
                f |= (uint16_t)(1u << bit4(2 * bi + i, 2 * bj + j));
    return f;
}

inline uint16_t embed_block_cols(uint16_t f42, int col0) {
    // f42 is a 4x2 mask, row-major bit (i*2+j). Place into 4x4 columns col0, col0+1.
    uint16_t f = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 2; j++)
            if ((f42 >> (i * 2 + j)) & 1)
                f |= (uint16_t)(1u << bit4(i, col0 + j));
    return f;
}

// Strassen 2x2, factors as 4-bit row-major masks.
inline void strassen2_terms(uint16_t U[7], uint16_t V[7], uint16_t W[7]) {
    auto b = [](int i, int j) { return 1u << (i * 2 + j); };
    uint16_t a11 = b(0, 0), a12 = b(0, 1), a21 = b(1, 0), a22 = b(1, 1);
    U[0] = a11 | a22; V[0] = a11 | a22; W[0] = a11 | a22;
    U[1] = a21 | a22; V[1] = a11;       W[1] = a21 | a22; // C21 and C22 via M2? standard below
    // Use the classic GF(2) form (minus = plus):
    // M1=(A11+A22)(B11+B22)
    // M2=(A21+A22)B11
    // M3=A11(B12+B22)
    // M4=A22(B21+B11)
    // M5=(A11+A12)B22
    // M6=(A21+A11)(B11+B12)
    // M7=(A12+A22)(B21+B22)
    // C11=M1+M4+M5+M7
    // C12=M3+M5
    // C21=M2+M4
    // C22=M1+M2+M3+M6
    U[0] = a11 | a22; V[0] = a11 | a22; W[0] = a11 | a22;          // C11, C22
    U[1] = a21 | a22; V[1] = a11;       W[1] = a21 | a22;          // C21, C22
    U[2] = a11;       V[2] = a12 | a22; W[2] = a12 | a22;          // C12, C22
    U[3] = a22;       V[3] = a21 | a11; W[3] = a11 | a21;          // C11, C21
    U[4] = a11 | a12; V[4] = a22;       W[4] = a11 | a12;          // C11, C12
    U[5] = a21 | a11; V[5] = a11 | a12; W[5] = a22;                // C22
    U[6] = a12 | a22; V[6] = a21 | a22; W[6] = a11;                // C11
}

inline Scheme strassen_squared() {
    uint16_t U[7], V[7], W[7];
    strassen2_terms(U, V, W);
    Scheme S{};
    for (int p = 0; p < 7; p++) {
        for (int q = 0; q < 7; q++) {
            // Outer product of block-Strassen terms, inner 2x2 also Strassen.
            // U_outer selects A-blocks; each A-block uses inner U[q].
            uint16_t u = 0, v = 0, w = 0;
            for (int bi = 0; bi < 2; bi++)
                for (int bj = 0; bj < 2; bj++)
                    if ((U[p] >> (bi * 2 + bj)) & 1) u ^= embed_block(U[q], bi, bj);
            for (int bj = 0; bj < 2; bj++)
                for (int bk = 0; bk < 2; bk++)
                    if ((V[p] >> (bj * 2 + bk)) & 1) v ^= embed_block(V[q], bj, bk);
            for (int bi = 0; bi < 2; bi++)
                for (int bk = 0; bk < 2; bk++)
                    if ((W[p] >> (bi * 2 + bk)) & 1) w ^= embed_block(W[q], bi, bk);
            add_term(S, u, v, w);
        }
    }
    full_reduce(S);
    return S;
}

// Naive <4,4,2>: A 4x4, B 4x2, C 4x2. 32 products.
inline void naive_442(uint16_t* U, uint16_t* V8, uint16_t* W8, int& r) {
    r = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 2; k++) {
                U[r] = (uint16_t)(1u << bit4(i, j));
                V8[r] = (uint16_t)(1u << (j * 2 + k));
                W8[r] = (uint16_t)(1u << (i * 2 + k));
                r++;
            }
}

// Two-level rectangular: 4 block products of 2x2, each inner Strassen = 28.
inline Scheme strassen_442_as_444(int col0) {
    uint16_t U[7], V[7], W[7];
    strassen2_terms(U, V, W);
    Scheme S{};
    // Blocks: A is 2x2 of 2x2; B is 2x1 of 2x2 (4x2). Four block products.
    for (int bi = 0; bi < 2; bi++)
        for (int bj = 0; bj < 2; bj++) {
            int bk = 0; // only one block-column of B
            (void)bk;
            for (int q = 0; q < 7; q++) {
                uint16_t u = embed_block(U[q], bi, bj);
                uint16_t v2 = V[q];
                uint16_t w2 = W[q];
                uint16_t v = 0, w = 0;
                // V block sits in rows 2*bj.. of the 4x2, columns 0..1, then placed at col0.
                uint16_t v42 = 0, w42 = 0;
                for (int i = 0; i < 2; i++)
                    for (int j = 0; j < 2; j++) {
                        if ((v2 >> (i * 2 + j)) & 1) v42 |= (uint16_t)(1u << ((2 * bj + i) * 2 + j));
                        if ((w2 >> (i * 2 + j)) & 1) w42 |= (uint16_t)(1u << ((2 * bi + i) * 2 + j));
                    }
                v = embed_block_cols(v42, col0);
                w = embed_block_cols(w42, col0);
                add_term(S, u, v, w);
            }
        }
    return S;
}

inline Scheme mm442_plus_442() {
    Scheme A = strassen_442_as_444(0);
    Scheme B = strassen_442_as_444(2);
    Scheme S{};
    for (int i = 0; i < A.r; i++) add_term(S, A.u[i], A.v[i], A.w[i]);
    for (int i = 0; i < B.r; i++) add_term(S, B.u[i], B.v[i], B.w[i]);
    full_reduce(S);
    return S;
}

inline Scheme naive_442_plus_442() {
    uint16_t U[32], V8[32], W8[32];
    int r = 0;
    naive_442(U, V8, W8, r);
    Scheme S{};
    for (int col0 : {0, 2}) {
        for (int t = 0; t < r; t++) {
            add_term(S, U[t], embed_block_cols(V8[t], col0), embed_block_cols(W8[t], col0));
        }
    }
    return S;
}

inline bool verify_or_die(const Scheme& S, const char* name) {
    bool ok = scheme_equals_matmul(S);
    std::fprintf(stderr, "seed %s rank=%d brent_ok=%d\n", name, S.r, (int)ok);
    return ok;
}
