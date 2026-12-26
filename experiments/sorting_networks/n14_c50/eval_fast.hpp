#pragma once

#include "eval.hpp"

// Faster distinct-output census: walk 64-input blocks and assemble 14-bit keys
// with word-level bit tests. Still exact over all 16384 inputs.
inline int distinct_outputs_fast(const Planes& p) {
    uint64_t seen[N_INPUTS / 64];
    std::memset(seen, 0, sizeof(seen));
    int distinct = 0;
    for (int k = 0; k < N_PLANES; ++k) {
        uint64_t bits[N_WIRES];
        for (int w = 0; w < N_WIRES; ++w) bits[w] = p.w[w][k];
        for (int b = 0; b < 64; ++b) {
            unsigned out = 0;
            for (int w = 0; w < N_WIRES; ++w)
                out |= (unsigned)((bits[w] >> b) & 1u) << w;
            uint64_t mask = 1ULL << (out & 63);
            uint64_t& slot = seen[out >> 6];
            if ((slot & mask) == 0) {
                slot |= mask;
                distinct++;
            }
        }
    }
    return distinct;
}

inline void analyze_planes_fast(const Planes& p, EvalDetail& d, bool collect_bad) {
    uint64_t seen[N_INPUTS / 64];
    uint64_t bad_seen[N_INPUTS / 64];
    std::memset(seen, 0, sizeof(seen));
    std::memset(bad_seen, 0, sizeof(bad_seen));
    int distinct = 0, failing = 0, bad_classes = 0, inversions = 0;
    d.n_seen = 0;
    d.n_bad = 0;
    for (int k = 0; k < N_PLANES; ++k) {
        uint64_t bits[N_WIRES];
        for (int w = 0; w < N_WIRES; ++w) bits[w] = p.w[w][k];
        uint64_t badmask = 0;
        for (int i = 0; i < N_WIRES - 1; ++i)
            badmask |= bits[i] & ~bits[i + 1];
        failing += __builtin_popcountll(badmask);
        for (int b = 0; b < 64; ++b) {
            unsigned out = 0;
            for (int w = 0; w < N_WIRES; ++w)
                out |= (unsigned)((bits[w] >> b) & 1u) << w;
            uint64_t mask = 1ULL << (out & 63);
            uint64_t& slot = seen[out >> 6];
            if ((slot & mask) == 0) {
                slot |= mask;
                distinct++;
                if (d.n_seen < N_INPUTS) d.seen[d.n_seen++] = (uint16_t)out;
            }
            if ((badmask >> b) & 1ULL) {
                uint64_t& bslot = bad_seen[out >> 6];
                if ((bslot & mask) == 0) {
                    bslot |= mask;
                    bad_classes++;
                    inversions += inversion_count((uint16_t)out);
                    if (collect_bad && d.n_bad < N_INPUTS) d.bad[d.n_bad++] = (uint16_t)out;
                }
            }
        }
    }
    d.score.failing = failing;
    d.score.distinct = distinct;
    d.score.bad_classes = bad_classes;
    d.score.inversions = inversions;
}
